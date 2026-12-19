import TlsClient.Proofs.Label

/-!
# HKDF on the provider's HMAC

`HmacLaw` is what the key schedule needs of a provider: its `hmac` writes RFC 2104's HMAC of the
concatenated parts in the first `Hash.length` octets of its output. The theorems here hold for
every provider that keeps it; the first-party provider's HMAC is the one `sha2-hmac`'s Lean check
proves equal to the same specification.

`tL` and `bL` are RFC 5869's `T(i)` and `T(1) | … | T(n)` on byte lists, and `expand_eq` restates
`Sha2.Spec.Hkdf.expand` through them.
-/

open Aeneas Aeneas.Std Result
open tls_client Sha2.Spec

namespace TlsClient.HkdfP

open SuiteP

/-- The bytes of a list, as the specification's byte string. -/
def B (l : List UInt8) : ByteArray := ⟨l.toArray⟩

theorem B_append (a b : List UInt8) : B (a ++ b) = B a ++ B b := by
  apply ByteArray.ext; simp [B]

theorem bs_eq_B (l : List Std.U8) : bs l = B (l.map w8) := rfl

theorem B_data (l : List UInt8) : (B l).data.toList = l := by simp [B]

theorem B_toList (b : ByteArray) : B b.data.toList = b := by
  apply ByteArray.ext; simp [B]

/-- HMAC on byte lists. -/
def hm (Hs : HashFunction) (K m : List UInt8) : List UInt8 := (hmac Hs (B K) (B m)).data.toList

/-- `T(i)` of RFC 5869 section 2.3. -/
def tL (Hs : HashFunction) (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => hm Hs K (tL Hs K info i ++ info ++ [UInt8.ofNat (i + 1)])

/-- `T(1) | … | T(n)` of RFC 5869 section 2.3. -/
def bL (Hs : HashFunction) (K info : List UInt8) : Nat → List UInt8
  | 0 => []
  | i + 1 => bL Hs K info i ++ tL Hs K info (i + 1)

theorem fold_eq (Hs : HashFunction) (K info : List UInt8) (n : Nat) :
    (List.range n).foldl
      (fun (acc : ByteArray × ByteArray) i =>
        let Ti := hmac Hs (B K) (acc.2 ++ B info ++ ByteArray.mk #[UInt8.ofNat (i + 1)])
        (acc.1 ++ Ti, Ti))
      (ByteArray.empty, ByteArray.empty) = (B (bL Hs K info n), B (tL Hs K info n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [show ByteArray.mk #[UInt8.ofNat (n + 1)] = B [UInt8.ofNat (n + 1)] from rfl,
      ← B_append, ← B_append, bL, tL, hm]
    simp only [B_append, B_toList]

theorem expand_eq (Hs : HashFunction) (K info : List UInt8) (Lo : Nat) :
    Hkdf.expand Hs (B K) (B info) Lo =
      if Lo > 255 * Hs.L then none
      else some (B ((bL Hs K info ((Lo + Hs.L - 1) / Hs.L)).take Lo)) := by
  unfold Hkdf.expand Hkdf.blocks
  split
  · rfl
  · simp only []
    rw [fold_eq]
    congr 1
    apply ByteArray.ext
    simp [B]

/-- What the key schedule needs of the provider's HMAC: RFC 2104's HMAC of the concatenated parts
in the first `Hash.length` octets. The bound keeps the length field of FIPS 180-4's padding in
range. -/
structure HmacLaw {P H K E M : Type} (inst : provider.Provider P H K E M) (p : P) : Prop where
  hmac : ∀ alg key (parts : Array (Slice Std.U8) 3#usize) out,
    (parts.val.flatMap (·.val)).length < 2 ^ 63 → inst.hmac p alg key parts out ⦃ out' =>
    (out'.val.take (specHash alg).L).map w8 =
      hm (specHash alg) (key.val.map w8) ((parts.val.flatMap (·.val)).map w8) ⦄

theorem hm_len (alg : suite.HashAlg) (out' : Array Std.U8 48#usize)
    (key : List UInt8) (m : List UInt8)
    (h : (out'.val.take (specHash alg).L).map w8 = hm (specHash alg) key m) :
    (hm (specHash alg) key m).length = (specHash alg).L := by
  have := (specHash_L alg).1
  rw [← h]; simp; omega

theorem ceil_eq (n L c : Nat) (hL : 0 < L) (h1 : n ≤ c * L) (h2 : c = 0 ∨ (c - 1) * L < n) :
    (n + L - 1) / L = c := by
  rcases c with _ | k
  · simp at h1; subst h1; exact Nat.div_eq_of_lt (by omega)
  · simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or] at h2
    rw [Nat.succ_mul] at h1
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul, Nat.succ_mul]; omega

/-- Hides list facts from `scalar_tac`, whose preprocessing loops on them. -/
def Hide (q : Prop) : Prop := q

theorem bL_len (Hs : HashFunction) (K info : List UInt8) (c L : Nat)
    (hc : (bL Hs K info c).length = c * L) (ht : (tL Hs K info (c + 1)).length = L) :
    (bL Hs K info (c + 1)).length = (c + 1) * L := by
  rw [bL, List.length_append, hc, ht, Nat.succ_mul]

section Rust
variable {P H K E M : Type} {inst : provider.Provider P H K E M} {p : P}

/-- The expand loop from block one fills `out` with the first `out.length` octets of
`T(1) | … | T(N)`, `N = ceil(L / HashLen)`. -/
theorem expand_loop_spec (law : HmacLaw inst p) (alg : suite.HashAlg) (prk info out : Slice Std.U8)
    (l : Std.Usize) (hl : l.val = (specHash alg).L) (hLo : out.length ≤ 255 * (specHash alg).L)
    (hI : info.length < 2 ^ 32)
    (t : Array Std.U8 48#usize) :
    schedule.expand_loop inst p alg prk info out l t 0#usize 0#usize 0#u8 ⦃ res =>
      res.2.2.val = out.length ∧ res.1.length = out.length ∧
      res.1.val.map w8 = (bL (specHash alg) (prk.val.map w8) (info.val.map w8)
        ((out.length + (specHash alg).L - 1) / (specHash alg).L)).take out.length ⦄ := by
  obtain ⟨hL48, hL0⟩ := specHash_L alg
  have hM : core.num.U8.MAX.val = 255 := by simp [core.num.U8.MAX, U8.rMax]
  have hhm := law.hmac alg prk
  generalize hLdef : (specHash alg).L = L at hl hLo hL48 hL0 hhm ⊢
  unfold schedule.expand_loop
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Array Std.U8 48#usize × Std.Usize × Std.Usize × Std.U8) =>
      out.length - x.2.2.2.1.val)
    (fun x => ∃ c, x.2.2.2.2.val = c ∧ x.2.2.2.1.val = min (c * L) out.length ∧
      x.1.length = out.length ∧ x.2.2.1.val = (if c = 0 then 0 else L) ∧
      (c = 0 ∨ (c - 1) * L < out.length) ∧
      Hide ((x.1.val.take x.2.2.2.1.val).map w8 =
          (bL (specHash alg) (prk.val.map w8) (info.val.map w8) c).take x.2.2.2.1.val ∧
        (x.2.1.val.take x.2.2.1.val).map w8 = tL (specHash alg) (prk.val.map w8) (info.val.map w8) c ∧
        (bL (specHash alg) (prk.val.map w8) (info.val.map w8) c).length = c * L))
  · rintro ⟨o, tt, tl, d, i⟩ ⟨c, hi, hd, hol, htl, hcl, hpre⟩
    simp only at hi hd hol htl hcl hpre ⊢
    unfold schedule.expand_loop.body
    simp only [Slice.len]
    split
    case isTrue hlt =>
      simp only [Slice.length] at hLo hol hd hcl ⊢
      have hlt' : d.val < out.val.length := by
        have : d.val < o.val.length := by simpa using hlt
        omega
      have hdc : d.val = c * L := by omega
      have hc255 : c < 255 := by
        have : c * L < 255 * L := by omega
        exact Nat.lt_of_mul_lt_mul_right this
      split
      case isFalse hgt =>
        exfalso; apply hgt; simp only [UScalar.lt_equiv, hM, hi]; omega
      case isTrue hle =>
        have hc1 : i.val + 1 ≤ U8.max := by simp [U8.max, U8.numBits]; omega
        step as ⟨i2, hi2⟩
        have htl48 : tl.val ≤ 48 := by rw [htl]; split <;> omega
        step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := tl } tt.to_slice (by simp [Slice.length, Array.to_slice]; exact htl48)
          as ⟨s, hs, hsl⟩
        step as ⟨s1, hs1⟩
        generalize hs2 : Array.make 3#usize [s, info, s1] = s2
        have hsv : s.val = tt.val.take tl.val := by
          rw [hs]; simp [List.slice, Array.to_slice]
        have hfl : s2.val.flatMap (fun x => x.val) = s.val ++ info.val ++ [i2] := by
          rw [← hs2]; simp [hs1, Array.to_slice, Array.make]
        have hshort : (s2.val.flatMap (fun x => x.val)).length < 2 ^ 63 := by
          have hI' : info.val.length < 2 ^ 32 := hI
          rw [hfl, hsv]; simp only [List.length_append, List.length_take, List.length_singleton]
          omega
        step with hhm as ⟨next1, hnext⟩
        step as ⟨_w, _hw⟩
        have hT : Hide ((next1.val.take L).map w8 =
            tL (specHash alg) (prk.val.map w8) (info.val.map w8) (c + 1)) := by
          rw [Hide, hnext, tL]
          congr 1
          rw [hfl, List.map_append, List.map_append, hsv, hpre.2.1, List.map_singleton, w8_ofNat,
            hi2, hi]
        have hTl : Hide ((tL (specHash alg) (prk.val.map w8) (info.val.map w8) (c + 1)).length = L) := by
          rw [Hide, ← (show _ = _ from hT)]; simp; omega
        clear hnext hhm
        step as ⟨i4, hi4, _⟩
        generalize hX : Usize.ofNatCore o.val.length _ = X at *
        have hol' : X.val = out.val.length := by rw [← hX]; simp [hol]
        rw [hol'] at hi4
        have htake : (if i4 < l then X - d else ok l)
            ⦃ tk => tk.val = min L (out.val.length - d.val) ⦄ := by
          split
          case isTrue h4 =>
            have h4' : i4.val < l.val := h4
            step as ⟨tk, htk⟩
            rw [htk, hol']; omega
          case isFalse h4 =>
            have h4' : ¬ i4.val < l.val := h4
            simp only [WP.spec_ok]; omega
        step with htake as ⟨tk, htk⟩
        step as ⟨i5, hi5⟩
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := d, «end» := i5 } o (by simp only [UScalar.le_equiv]; omega)
          (by simp [Slice.length]; omega)
          as ⟨s3, back, hs3, hs3l, hback⟩
        step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := tk } next1.to_slice (by simp [Slice.length, Array.to_slice]; omega)
          as ⟨s4, hs4, hs4l⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4
          (by rw [hs3l, hs4l]; omega) as ⟨s5, hs5⟩
        have htkL : tk.val ≤ L := by rw [htk]; omega
        have htk0 : 0 < tk.val := by rw [htk]; omega
        have hs4v : s4.val = next1.val.take tk.val := by
          rw [hs4]; simp [List.slice, Array.to_slice]
        have hic : i2.val = c + 1 := by rw [hi2, hi]
        rw [hic]
        refine ⟨?_, ?_, by simp [hl], ?_, ?_, ?_⟩
        · rw [hi5, htk, hdc]; rw [Nat.succ_mul]; omega
        · simp [hback, hol]
        · right; simp; omega
        · refine ⟨?_, ?_, bL_len _ _ _ c L hpre.2.2 hTl⟩
          · have hb : (back s5).val.take i5.val = o.val.take d.val ++ next1.val.take tk.val := by
              rw [hback, hs5, hs4v, hi5, Slice.setSlice!_val]
              have hlen : (next1.val.take tk.val).length = tk.val := by simp; omega
              have := take_setSlice o.val (next1.val.take tk.val) d.val _ rfl (by rw [hlen]; omega)
              rwa [hlen] at this
            have hbc : (bL (specHash alg) (prk.val.map w8) (info.val.map w8) c).length = d.val := by
              rw [hpre.2.2, hdc]
            have htT : (next1.val.take tk.val).map w8 =
                (tL (specHash alg) (prk.val.map w8) (info.val.map w8) (c + 1)).take tk.val := by
              rw [← (show _ = _ from hT), ← List.map_take, List.take_take, Nat.min_eq_left htkL]
            have hb1 : (bL (specHash alg) (prk.val.map w8) (info.val.map w8) c).take d.val =
                bL (specHash alg) (prk.val.map w8) (info.val.map w8) c :=
              List.take_of_length_le (le_of_eq hbc)
            have hb2 : (bL (specHash alg) (prk.val.map w8) (info.val.map w8) c).take (d.val + tk.val) =
                bL (specHash alg) (prk.val.map w8) (info.val.map w8) c :=
              List.take_of_length_le (by rw [hbc]; omega)
            rw [hb, List.map_append, hpre.1, hb1, htT, bL, hi5, List.take_append, hb2, hbc,
              Nat.add_sub_cancel_left]
          · rw [hl]; exact hT
        · rw [hi5]; omega
    case isFalse hge =>
      simp only [WP.spec_ok]
      simp only [Slice.length] at hLo hol hd hcl ⊢
      have hge' : o.val.length ≤ d.val := by
        have : ¬ d.val < o.val.length := by simpa using hge
        omega
      have hdo : d.val = out.val.length := by omega
      have hcover : out.val.length ≤ c * L := by omega
      have hN : (out.val.length + L - 1) / L = c := ceil_eq _ _ _ hL0 hcover hcl
      refine ⟨hdo, hol, ?_⟩
      rw [hN, ← hdo, ← hpre.1, List.take_of_length_le (by omega)]
  · exact ⟨0, by simp, by simp, rfl, by simp, Or.inl rfl, by simp [Hide, bL, tL]⟩

/-- `expand`: RFC 5869's HKDF-Expand of `out.length` octets, for every output length the RFC
allows. Longer outputs are the assertion's panic. -/
theorem expand_spec (law : HmacLaw inst p) (alg : suite.HashAlg) (prk info out : Slice Std.U8)
    (hLo : out.length ≤ 255 * (specHash alg).L) (hI : info.length < 2 ^ 32) :
    schedule.expand inst p alg prk info out ⦃ out' => out'.length = out.length ∧
      Hkdf.expand (specHash alg) (bs prk.val) (bs info.val) out.length = some (bs out'.val) ⦄ := by
  obtain ⟨hL48, hL0⟩ := specHash_L alg
  have hM : schedule.MAX_HKDF_BLOCKS.val = 255 := by simp [schedule.MAX_HKDF_BLOCKS]
  unfold schedule.expand
  step with len_spec alg as ⟨l, hl⟩
  step as ⟨i1, hi1⟩
  step
  apply WP.spec_bind (expand_loop_spec law alg prk info out l hl hLo hI (Array.repeat 48#usize 0#u8))
  rintro ⟨o1, t1, d1⟩ ⟨hd1, hol1, hov1⟩
  simp only at hd1 hol1 hov1 ⊢
  step as ⟨_w, _hw⟩
  step
  refine ⟨hol1, ?_⟩
  rw [bs_eq_B, bs_eq_B, expand_eq, if_neg (by omega), bs_eq_B, hov1]

end Rust

end TlsClient.HkdfP
