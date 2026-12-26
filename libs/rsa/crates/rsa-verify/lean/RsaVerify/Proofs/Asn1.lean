/-
`src/asn1.rs` and `src/oids.rs`: the values of INTEGER and OBJECT IDENTIFIER contents octets (X.690
sections 8.3 and 8.19), and the integer operations on them.
-/
import RsaVerify.Proofs.Integer
import RsaVerify.Proofs.Pkcs1

open Aeneas Aeneas.Std Result
open rsa_verify

namespace RsaVerify

/-! ## OBJECT IDENTIFIER -/

/-- Base-128 digits (section 8.19.2): an octet with its top bit set continues the subidentifier. -/
def subIds : List Nat → Nat → List Nat
  | [], _ => []
  | b :: t, acc => if b < 128 then (acc * 128 + b) :: subIds t 0 else subIds t (acc * 128 + (b - 128))

/-- The arcs of contents octets: the first subidentifier is `40 a + b` with `a ≤ 2` (section
8.19.4). -/
def arcsOf (b : List Nat) : List Nat :=
  match subIds b 0 with
  | [] => []
  | x :: t => min (x / 40) 2 :: (x - 40 * min (x / 40) 2) :: t

/-- A subidentifier in the fewest octets (section 8.19.2). -/
def subIdOctets (n : Nat) (more : Nat := 0) : List Nat :=
  if _h : n < 128 then [n + more] else subIdOctets (n / 128) 128 ++ [n % 128 + more]

theorem subIdOctets_lt (n more : Nat) (h : n < 128) : subIdOctets n more = [n + more] := by
  rw [subIdOctets, dite_eq_left h]

theorem subIdOctets_ge (n more : Nat) (h : 128 ≤ n) :
    subIdOctets n more = subIdOctets (n / 128) 128 ++ [n % 128 + more] := by
  rw [subIdOctets, dite_eq_right (by omega)]

/-- The contents octets of an identifier. -/
def arcOctets : List Nat → List Nat
  | a :: b :: t => subIdOctets (40 * a + b) ++ t.flatMap (subIdOctets ·)
  | _ => []

/-- The identifier that contents octets encode; no arcs when they aren't DER, which needs each
subidentifier in its fewest octets. -/
def oidOf (b : List Std.U8) : Rsa.Spec.Asn1.Oid :=
  let arcs := arcsOf (b.map (·.val))
  if arcOctets arcs = b.map (·.val) then arcs else []

/-- Contents octets decode to an identifier exactly when they are its encoding. -/
theorem oidOf_eq (b c : List Std.U8) (o : Rsa.Spec.Asn1.Oid) (hne : o ≠ [])
    (hd : arcsOf (c.map (·.val)) = o) (he : arcOctets o = c.map (·.val)) : oidOf b = o ↔ b = c := by
  constructor
  · intro h
    unfold oidOf at h
    simp only at h
    split at h
    · rename_i h1
      rw [h, he] at h1
      exact (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h1).symm
    · exact absurd h.symm hne
  · rintro rfl
    simp [oidOf, hd, he]

theorem oid_is (o : asn1.Oid) (c : Slice Std.U8) :
    asn1.Oid.is o c = ok (decide (o.val = c.val)) := by
  obtain ⟨r, h, rfl⟩ := eq_ok_of_spec (slice_eq_spec o c)
  exact h

/-- `Oid::is` against a constant whose arcs are `arcs`. -/
theorem oid_is_spec (o : asn1.Oid) (c : Slice Std.U8) (arcs : Rsa.Spec.Asn1.Oid) (hne : arcs ≠ [])
    (hd : arcsOf (c.val.map (·.val)) = arcs) (he : arcOctets arcs = c.val.map (·.val)) :
    asn1.Oid.is o c = ok (decide (oidOf o.val = arcs)) := by
  rw [oid_is]
  congr 1
  rw [decide_eq_decide]
  exact (oidOf_eq _ _ _ hne hd he).symm

/-- Closes `Oid::is` against one constant: its octets and the specification's arcs encode each
other. -/
macro "oid_const" c:ident s:ident : tactic => `(tactic|
  (apply oid_is_spec <;>
    simp [$c:ident, $s:ident, Array.make, Array.val_to_slice, Rsa.Spec.Asn1.pkcs1,
      Rsa.Spec.Asn1.hashAlgs, arcsOf, subIds, arcOctets, subIdOctets_lt, subIdOctets_ge]))

theorem is_rsaEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.rsaEncryption)) := by
  oid_const oids.RSA_ENCRYPTION Rsa.Spec.Asn1.rsaEncryption

theorem is_sha1WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA1_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha1WithRSAEncryption)) := by
  oid_const oids.SHA1_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha1WithRSAEncryption

theorem is_idMgf1 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_MGF1) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idMgf1)) := by
  oid_const oids.ID_MGF1 Rsa.Spec.Asn1.idMgf1

theorem is_idRsassaPss (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_RSASSA_PSS) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idRsassaPss)) := by
  oid_const oids.ID_RSASSA_PSS Rsa.Spec.Asn1.idRsassaPss

theorem is_sha256WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA256_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha256WithRSAEncryption)) := by
  oid_const oids.SHA256_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha256WithRSAEncryption

theorem is_sha384WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA384_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha384WithRSAEncryption)) := by
  oid_const oids.SHA384_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha384WithRSAEncryption

theorem is_sha512WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA512_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha512WithRSAEncryption)) := by
  oid_const oids.SHA512_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha512WithRSAEncryption

theorem is_sha224WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA224_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha224WithRSAEncryption)) := by
  oid_const oids.SHA224_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha224WithRSAEncryption

theorem is_sha512_224WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA512_224_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha512_224WithRSAEncryption)) := by
  oid_const oids.SHA512_224_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha512_224WithRSAEncryption

theorem is_sha512_256WithRSAEncryption (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.SHA512_256_WITH_RSA_ENCRYPTION) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.sha512_256WithRSAEncryption)) := by
  oid_const oids.SHA512_256_WITH_RSA_ENCRYPTION Rsa.Spec.Asn1.sha512_256WithRSAEncryption

theorem is_idSha1 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA1) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha1)) := by
  oid_const oids.ID_SHA1 Rsa.Spec.Asn1.idSha1

theorem is_idSha256 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA256) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha256)) := by
  oid_const oids.ID_SHA256 Rsa.Spec.Asn1.idSha256

theorem is_idSha384 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA384) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha384)) := by
  oid_const oids.ID_SHA384 Rsa.Spec.Asn1.idSha384

theorem is_idSha512 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA512) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha512)) := by
  oid_const oids.ID_SHA512 Rsa.Spec.Asn1.idSha512

theorem is_idSha224 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA224) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha224)) := by
  oid_const oids.ID_SHA224 Rsa.Spec.Asn1.idSha224

theorem is_idSha512_224 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA512_224) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha512_224)) := by
  oid_const oids.ID_SHA512_224 Rsa.Spec.Asn1.idSha512_224

theorem is_idSha512_256 (o : asn1.Oid) : asn1.Oid.is o (Array.to_slice oids.ID_SHA512_256) =
    ok (decide (oidOf o.val = Rsa.Spec.Asn1.idSha512_256)) := by
  oid_const oids.ID_SHA512_256 Rsa.Spec.Asn1.idSha512_256

/-! ## INTEGER -/

/-- The value of contents octets: two's complement, most significant first (section 8.3.3); zero
without octets, which DER doesn't produce. -/
def intOf (l : List Std.U8) : Int :=
  if 0 < l.length ∧ 128 ≤ (l[0]!).val then (osn l : Int) - 256 ^ l.length else osn l

theorem intOf_neg (l : List Std.U8) : intOf l < 0 ↔ 0 < l.length ∧ 128 ≤ (l[0]!).val := by
  have h := osn_lt l
  have h' : (osn l : Int) < 256 ^ l.length := by exact_mod_cast h
  unfold intOf
  split
  · rename_i hc; exact ⟨fun _ => hc, fun _ => by omega⟩
  · rename_i hc; exact ⟨fun h => absurd h (by omega), fun h => absurd h hc⟩

theorem intOf_nonneg (l : List Std.U8) (h : 0 ≤ intOf l) : intOf l = osn l := by
  have : ¬ (0 < l.length ∧ 128 ≤ (l[0]!).val) := fun hc => by
    have := (intOf_neg l).mpr hc; omega
  rw [intOf, ite_eq_right this]

theorem top_bit (x : Std.U8) : (x &&& 128#u8).val = 0 ↔ x.val < 128 := by
  have key : ∀ n < 256, n &&& 128 = 0 ↔ n < 128 := by decide +kernel
  rw [UScalar.val_and]
  exact key x.val (by scalar_tac)

theorem is_negative_spec (x : asn1.Integer) :
    asn1.Integer.is_negative x ⦃ r => r = decide (intOf x.val < 0) ⦄ := by
  unfold asn1.Integer.is_negative
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i h
    have : x.val.length = 0 := by simpa using h
    simp [WP.spec_ok, intOf_neg, this]
  · rename_i h
    have hl : 0 < x.val.length := by
      rcases Nat.eq_zero_or_pos x.val.length with h0 | h0
      · exact absurd (by simpa using h0) h
      · exact h0
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have h0 : x.val[0]! = i := by rw [hi]; simp [hl]
    have ht := top_bit i
    simp only [intOf_neg, hl, true_and, h0]
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq]
    have hz : i1 = 0#u8 ↔ i1.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [hz, hi1, ht]
    omega

/-- `Integer::less_than` on nonnegative values, which `resolve` gives. -/
theorem integer_less_than_spec (a b : asn1.Integer) (ha : 0 ≤ intOf a.val) (hb : 0 ≤ intOf b.val) :
    asn1.Integer.less_than a b ⦃ r => r = decide (intOf a.val < intOf b.val) ⦄ := by
  unfold asn1.Integer.less_than
  step with is_negative_spec a as ⟨n, hn⟩
  have hn' : n = false := by rw [hn]; simpa using ha
  simp only [hn', massert, Bool.false_eq_true, not_false_eq_true, ite_true, bind_ok]
  step with is_negative_spec b as ⟨m, hm⟩
  have hm' : m = false := by rw [hm]; simpa using hb
  simp only [hm', Bool.false_eq_true, not_false_eq_true, ite_true, bind_ok]
  step with strip_leading_zeros_spec a as ⟨s, hs, ht, _⟩
  step with strip_leading_zeros_spec b as ⟨s1, hs1, ht1, _⟩
  step with less_than_spec s s1 ht ht1 as ⟨r, hr⟩
  rw [hr, hs, hs1, intOf_nonneg _ ha, intOf_nonneg _ hb]
  simp

/-- The value by its first octet, read as signed. -/
def signed (x : Std.U8) : Int := if 128 ≤ x.val then (x.val : Int) - 256 else x.val

theorem intOf_cons (x : Std.U8) (t : List Std.U8) :
    intOf (x :: t) = signed x * 256 ^ t.length + osn t := by
  unfold intOf signed
  simp only [List.length_cons, Nat.zero_lt_succ, true_and, List.getElem!_cons_zero, osn]
  split <;> push_cast <;> ring

theorem signed_range (x : Std.U8) : -128 ≤ signed x ∧ signed x ≤ 127 := by
  have : x.val < 256 := u8_lt x
  unfold signed; split <;> omega

/-- The sign octet of the next one. -/
def signOf (y : Std.U8) : Nat := if y.val < 128 then 0 else 255

theorem sign_octet_spec (y : Std.U8) : asn1.sign_octet y ⦃ r => r.val = signOf y ⦄ := by
  unfold asn1.sign_octet signOf
  step as ⟨i, hi⟩
  have hz : i = 0#u8 ↔ i.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [hi, top_bit] at hz
  split
  · rename_i h; simp [hz.mp h, WP.spec_ok]
  · rename_i h; simpa [WP.spec_ok] using fun hc => h (hz.mpr hc)

/-- A repeated sign octet doesn't change the value. -/
theorem intOf_skip (x y : Std.U8) (t : List Std.U8) (h : x.val = signOf y) :
    intOf (x :: y :: t) = intOf (y :: t) := by
  have hx : signed x = if y.val < 128 then 0 else -1 := by
    unfold signOf at h; unfold signed
    split at h <;> rw [h] <;> simp [*]
  rw [intOf_cons, intOf_cons, hx]
  simp only [List.length_cons, osn, signed]
  by_cases hy : y.val < 128
  · rw [ite_eq_left hy, ite_eq_right (by omega)]; push_cast; ring
  · rw [ite_eq_right hy, ite_eq_left (by omega)]; push_cast; ring

/-- Octets in the shortest encoding: one, or a first octet that isn't the sign of the second
(section 8.3.2). -/
def Shortest (l : List Std.U8) : Prop :=
  0 < l.length ∧ (1 < l.length → (l[0]!).val ≠ signOf l[1]!)

/-- The shortest encoding has at least two octets only outside the range of fewer. -/
theorem shortest_range (x y : Std.U8) (t : List Std.U8) (h : x.val ≠ signOf y) :
    intOf (x :: y :: t) < -128 * 256 ^ t.length ∨ 128 * 256 ^ t.length ≤ intOf (x :: y :: t) := by
  have ho : (osn t : Int) < 256 ^ t.length := by exact_mod_cast osn_lt t
  have hx : x.val < 256 := u8_lt x
  have hy : y.val < 256 := u8_lt y
  rw [intOf_cons]
  simp only [List.length_cons, osn]
  push_cast
  rw [pow_succ]
  have hq : (0 : Int) < 256 ^ t.length := by positivity
  generalize (256 : Int) ^ t.length = Q at *
  have hy' : (y.val : Int) * Q ≤ 255 * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
  have e : signed x * (Q * 256) = 256 * (signed x * Q) := by ring
  have h0 : (0 : Int) ≤ (y.val : Int) * Q := by positivity
  have h1 : (0 : Int) ≤ osn t := by positivity
  rw [e]
  unfold signOf at h
  unfold signed
  split at h
  · rename_i hy1
    have hy2 : (y.val : Int) * Q ≤ 127 * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
    split
    · have : ((x.val : Int) - 256) * Q ≤ -1 * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
      left; omega
    · have : 1 * Q ≤ (x.val : Int) * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
      right; omega
  · rename_i hy1
    have hy2 : 128 * Q ≤ (y.val : Int) * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
    split
    · have : ((x.val : Int) - 256) * Q ≤ -2 * Q := Int.mul_le_mul_of_nonneg_right (by omega) hq.le
      left; omega
    · have : 0 ≤ (x.val : Int) * Q := by positivity
      right; omega

theorem intOf_range (x : Std.U8) (t : List Std.U8) :
    -128 * 256 ^ t.length ≤ intOf (x :: t) ∧ intOf (x :: t) < 128 * 256 ^ t.length := by
  have ho : (osn t : Int) < 256 ^ t.length := by exact_mod_cast osn_lt t
  obtain ⟨h1, h2⟩ := signed_range x
  rw [intOf_cons]
  have hq : (0 : Int) < 256 ^ t.length := by positivity
  generalize (256 : Int) ^ t.length = Q at *
  constructor <;> nlinarith

theorem shortest_length {a b : List Std.U8} (ha : Shortest a) (hb : Shortest b)
    (h : intOf a = intOf b) : b.length ≤ a.length := by
  match a, b, ha, hb with
  | x :: s, [y], _, _ => simp
  | x :: s, y :: z :: t, _, hb =>
    by_contra hc
    simp only [List.length_cons] at hc
    have hr := shortest_range y z t (by simpa using hb.2 (by simp))
    obtain ⟨h1, h2⟩ := intOf_range x s
    have hp : (256 : Int) ^ s.length ≤ 256 ^ t.length := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h] at h1 h2
    rcases hr with hr | hr <;> omega

theorem shortest_inj {a b : List Std.U8} (ha : Shortest a) (hb : Shortest b)
    (h : intOf a = intOf b) : a = b := by
  have hl : a.length = b.length :=
    Nat.le_antisymm (shortest_length hb ha h.symm) (shortest_length ha hb h)
  apply osn_inj hl
  have h1 := osn_lt a
  have h2 := osn_lt b
  have e1 : (osn a : Int) < 256 ^ a.length := by exact_mod_cast h1
  have e2 : (osn b : Int) < 256 ^ a.length := by rw [hl]; exact_mod_cast h2
  unfold intOf at h
  rw [← hl] at h
  split at h <;> split at h <;> omega

theorem minimal_spec (x : Slice Std.U8) :
    asn1.minimal x ⦃ r => intOf r.val = intOf x.val ∧ Shortest r.val ⦄ := by
  unfold asn1.minimal asn1.minimal_loop
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i h
    have : x.val = [] := by simpa using h
    simp [WP.spec_ok, this, intOf, Shortest, osn, Array.make, Array.val_to_slice]
  rename_i h
  have hl : 0 < x.val.length := by
    rcases Nat.eq_zero_or_pos x.val.length with h0 | h0
    · exact absurd (by simpa using h0) h
    · exact h0
  have hloop : loop (fun start => asn1.minimal_loop.body x start) 0#usize
      ⦃ s => s.val < x.val.length ∧ intOf (x.val.drop s.val) = intOf x.val ∧
        Shortest (x.val.drop s.val) ⦄ := by
    apply loop.spec_decr_nat (fun (s : Std.Usize) => x.val.length - s.val)
      (fun s => s.val < x.val.length ∧ intOf (x.val.drop s.val) = intOf x.val)
    · rintro s ⟨hs, ho⟩
      unfold asn1.minimal_loop.body
      step as ⟨i, hi⟩
      have h0 : x.val.drop s.val = x.val[s.val] :: x.val.drop (s.val + 1) :=
        List.drop_eq_getElem_cons hs
      split
      · rename_i hlt
        have hlt' : s.val + 1 < x.val.length := by
          have := (UScalar.lt_equiv _ _).mp hlt; rw [hi] at this; simpa using this
        have h1 : x.val.drop (s.val + 1) = x.val[s.val + 1] :: x.val.drop (s.val + 1 + 1) :=
          List.drop_eq_getElem_cons hlt'
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step with sign_octet_spec b as ⟨c, hc⟩
        have hb' : b = x.val[s.val + 1] := by rw [hb]; simp [hi]
        split
        · rename_i hne
          have hne' : a.val ≠ c.val := by
            intro hq; simp [UScalar.eq_of_val_eq hq] at hne
          simp only [WP.spec_ok]
          refine ⟨hs, ho, ?_⟩
          rw [h0, h1, ← ha, ← hb']
          refine ⟨by simp, fun _ => ?_⟩
          simpa [← hc] using hne'
        · rename_i hne
          have heq : a = c := UScalar.eq_of_val_eq (by simpa using hne)
          simp only [WP.spec_ok]
          refine ⟨by omega, ?_, by omega⟩
          rw [← ho, h0, hi, h1, ← ha, ← hb', intOf_skip _ _ _ (by rw [heq, hc])]
      · rename_i hlt
        have hlt' : x.val.length = s.val + 1 := by
          have : ¬ (s.val + 1 < x.val.length) := fun hc => hlt ((UScalar.lt_equiv _ _).mpr (by
            rw [hi]; simpa using hc))
          omega
        simp only [WP.spec_ok]
        refine ⟨hs, ho, ?_, ?_⟩ <;> simp [List.length_drop, hlt']
    · exact ⟨hl, by simp⟩
  step with hloop as ⟨s, hs, ho, hsh⟩
  step as ⟨r, hr⟩
  have hr' : r.val = x.val.drop s.val := hr
  rw [hr']
  exact ⟨ho, hsh⟩

/-- `Integer::equals` compares values, whatever the encodings. -/
theorem equals_spec (a b : asn1.Integer) :
    asn1.Integer.equals a b ⦃ r => r = decide (intOf a.val = intOf b.val) ⦄ := by
  unfold asn1.Integer.equals
  step with minimal_spec a as ⟨s, hs, hs'⟩
  step with minimal_spec b as ⟨t, ht, ht'⟩
  apply WP.spec_mono (slice_eq_spec s t)
  intro r hr
  rw [hr, decide_eq_decide, ← hs, ← ht]
  exact ⟨fun h => by rw [h], shortest_inj hs' ht'⟩

/-- The value of a nonnegative integer, or `usize::MAX` when it's larger. -/
theorem to_usize_saturating_spec (x : asn1.Integer) (hx : 0 ≤ intOf x.val) :
    asn1.Integer.to_usize_saturating x ⦃ r =>
      r.val = min (intOf x.val).toNat Usize.max ⦄ := by
  unfold asn1.Integer.to_usize_saturating
  step with is_negative_spec x as ⟨n, hn⟩
  have hn' : n = false := by rw [hn]; simpa using hx
  simp only [hn', massert, Bool.false_eq_true, not_false_eq_true, ite_true, bind_ok]
  step with strip_leading_zeros_spec x as ⟨m, hm, _, _⟩
  rw [intOf_nonneg _ hx, ← hm, Int.toNat_natCast]
  unfold asn1.Integer.to_usize_saturating_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.Usize) => m.val.length - p.2.val)
    (fun p => p.2.val ≤ m.val.length ∧ p.1.val = osn (m.val.take p.2.val))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    simp only at hi hv
    have hsplit : osn m.val = osn (m.val.take i.val) * 256 ^ (m.val.length - i.val) +
        osn (m.val.drop i.val) := by
      conv_lhs => rw [← List.take_append_drop i.val m.val, osn_append, List.length_drop]
    have hmax : Usize.max % 256 = 255 := by
      rcases System.Platform.numBits_eq with hb | hb <;>
        simp [Usize.max, Usize.numBits, hb]
    have hMAX : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
    unfold asn1.Integer.to_usize_saturating_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < m.val.length := by scalar_tac
      step as ⟨q, hq⟩
      split
      · rename_i hgt
        have hgt' : Usize.max / 256 < v.val := by scalar_tac
        have hp : 256 ≤ 256 ^ (m.val.length - i.val) := by
          calc 256 = 256 ^ 1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_left v.val hp
        rw [← hv] at hsplit
        simp only [WP.spec_ok]
        rw [hMAX]
        omega
      · rename_i hgt
        have hgt' : v.val ≤ Usize.max / 256 := by scalar_tac
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have h5 : i5.val = i4.val := by rw [hi5]; scalar_tac
        have := u8_lt i4
        step as ⟨v1, hv1⟩
        step as ⟨i6, hi6⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi6, List.take_succ_eq_append_getElem hlt', osn_append, ← hv, osn_singleton, hv1, hi3,
          h5, hi4, List.length_singleton, Nat.pow_one]
    · rename_i hlt
      have hlt' : i.val = m.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hlt', List.take_length] at hv
      have : v.val ≤ Usize.max := by scalar_tac
      rw [← hv]; omega
  · simp [osn]

end RsaVerify
