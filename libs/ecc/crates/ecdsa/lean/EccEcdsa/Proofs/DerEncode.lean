/-
`src/der.rs`'s encoder against the specification's DER encoding of `Ecdsa-Sig-Value`
(`Ecc.Spec.Der.encodeSignature`, X.690 §8 with the restrictions of §10): for two big-endian
integers of 1 to 32,000 octets, `encode_signature` writes the specification's encoding to the front
of the buffer and returns its length, or refuses a shorter buffer and leaves it unchanged
(`encode_signature_spec`).
-/
import EccEcdsa.Proofs.DerDecode

open Aeneas Aeneas.Std Result WP
open Ecc.Spec Ecc.Spec.Der
open Ecc.Spec.Ecdsa (bitLen)

namespace ecc_ecdsa.Der

open _root_.ecc_field (toBytes)

/-! ## Minimal octets -/

theorem integerToOctets_succ (x n : Nat) :
    integerToOctets x (n + 1) = UInt8.ofNat (x / 256 ^ n % 256) :: integerToOctets x n := by
  unfold integerToOctets
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [show n + 1 - 1 - i.succ = n - 1 - i by omega]

/-- SEC 1 v2.0 §2.3.7 undoes §2.3.8 at the same length. -/
theorem octets_roundtrip (l : Bytes) : integerToOctets (octetsToInteger l) l.length = l := by
  have gen : ∀ (l : Bytes) (a : Nat),
      integerToOctets (a * 256 ^ l.length + octetsToInteger l) l.length = l := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons b l ih =>
      intro a
      have hlt := octets_lt l
      have hb : b.toNat < 256 := b.toNat_lt
      have hpos : 0 < 256 ^ l.length := by positivity
      rw [List.length_cons, integerToOctets_succ, octets_cons]
      congr 1
      · rw [show a * 256 ^ (l.length + 1) + (b.toNat * 256 ^ l.length + octetsToInteger l) =
            octetsToInteger l + 256 ^ l.length * (256 * a + b.toNat) by rw [pow_succ]; ring,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        simp
      · rw [show a * 256 ^ (l.length + 1) + (b.toNat * 256 ^ l.length + octetsToInteger l) =
            (a * 256 + b.toNat) * 256 ^ l.length + octetsToInteger l by rw [pow_succ]; ring]
        exact ih _
  simpa using gen l 0

/-- A value with a nonzero leading octet has as many octets as its bit length needs. -/
theorem bitLen_octets (b : UInt8) (l : Bytes) (hb : b ≠ 0) :
    (bitLen (octetsToInteger (b :: l)) + 7) / 8 = l.length + 1 := by
  have h1 := octets_ge b l hb
  have h2 := octets_lt (b :: l)
  have hpos : 0 < 256 ^ l.length := by positivity
  set x := octetsToInteger (b :: l)
  have hx : x ≠ 0 := by omega
  have e : ∀ n : Nat, 256 ^ n = 2 ^ (8 * n) := fun n => by rw [pow_mul]; norm_num
  rw [e] at h1
  rw [e, List.length_cons] at h2
  have g1 : 8 * l.length ≤ Nat.log2 x := (Nat.le_log2 hx).mpr h1
  have g2 : Nat.log2 x < 8 * (l.length + 1) := (Nat.log2_lt hx).mpr h2
  unfold bitLen
  omega

/-- X.690 §8.3.2's contents of a value with a nonzero leading octet. -/
theorem contents_of_nonzero (b : UInt8) (l : Bytes) (hb : b ≠ 0) :
    encodeIntegerContents (octetsToInteger (b :: l)) =
      if b ≥ 0x80 then 0x00 :: b :: l else b :: l := by
  have hx : octetsToInteger (b :: l) ≠ 0 := by
    have := octets_ge b l hb
    have : 0 < 256 ^ l.length := by positivity
    omega
  unfold encodeIntegerContents
  rw [ite_eq_right hx, bitLen_octets b l hb, ← List.length_cons (a := b), octets_roundtrip]
  rfl

theorem contents_zero : encodeIntegerContents 0 = [0] := by decide

/-! ## Writing into a buffer -/

/-- `l` with `b` written at `k`. -/
def put (l : List Std.U8) (k : Nat) (b : List Std.U8) : List Std.U8 :=
  l.take k ++ b ++ l.drop (k + b.length)

theorem put_nil (l : List Std.U8) (k : Nat) : put l k [] = l := by simp [put]

theorem put_length (l : List Std.U8) (k : Nat) (b : List Std.U8) (h : k + b.length ≤ l.length) :
    (put l k b).length = l.length := by
  simp only [put, List.length_append, List.length_take, List.length_drop]; omega

theorem put_put (l : List Std.U8) (k : Nat) (b c : List Std.U8) (h : k + b.length ≤ l.length) :
    put (put l k b) (k + b.length) c = put l k (b ++ c) := by
  have e : (l.take k ++ b).length = k + b.length := by
    simp only [List.length_append, List.length_take]; omega
  simp only [put]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, List.drop_eq_nil_of_le (by omega), e, List.nil_append, List.drop_drop,
    List.length_append]
  simp only [List.append_assoc]
  congr 3
  congr 1
  omega

theorem set_eq_put (l : List Std.U8) (k : Nat) (x : Std.U8) (h : k < l.length) :
    l.set k x = put l k [x] := by
  rw [put, List.set_eq_take_append_cons_drop, ite_eq_left h]
  simp

theorem put_set (l : List Std.U8) (k : Nat) (b : List Std.U8) (x : Std.U8)
    (h : k + b.length < l.length) :
    (put l k b).set (k + b.length) x = put l k (b ++ [x]) := by
  rw [set_eq_put _ _ _ (by rw [put_length _ _ _ (by omega)]; exact h), put_put _ _ _ _ (by omega)]

/-- The octet string of a list of bytes. -/
def toB (l : List Std.U8) : Bytes := l.map fun b => UInt8.ofNat b.val

/-- The buffer after `b` is written at `at'`, with the index after it. -/
def Wrote (out : Slice Std.U8) (at' : Nat) (B : Bytes) (next : Std.Usize) (out' : Slice Std.U8) :
    Prop :=
  ∃ b : List Std.U8, toB b = B ∧ next.val = at' + B.length ∧ out'.val = put out.val at' b

theorem Wrote.trans {o0 o1 o2 : Slice Std.U8} {k : Nat} {A B : Bytes} {n1 n2 : Std.Usize}
    (h1 : Wrote o0 k A n1 o1) (h2 : Wrote o1 n1.val B n2 o2)
    (h : k + A.length ≤ o0.val.length) : Wrote o0 k (A ++ B) n2 o2 := by
  obtain ⟨a, ha, hn1, ho1⟩ := h1
  obtain ⟨b, hb, hn2, ho2⟩ := h2
  have hal : A.length = a.length := by rw [← ha]; simp [toB]
  refine ⟨a ++ b, by rw [← ha, ← hb]; simp [toB], by rw [hn2, hn1, List.length_append]; omega, ?_⟩
  rw [ho2, ho1, hn1, hal, put_put _ _ _ _ (by omega)]

theorem Wrote.length {o0 o1 : Slice Std.U8} {k : Nat} {A : Bytes} {n1 : Std.Usize}
    (h1 : Wrote o0 k A n1 o1) (h : k + A.length ≤ o0.val.length) :
    o1.val.length = o0.val.length := by
  obtain ⟨a, ha, -, ho1⟩ := h1
  have hal : A.length = a.length := by rw [← ha]; simp [toB]
  rw [ho1, put_length _ _ _ (by omega)]

theorem wrote_one (out : Slice Std.U8) (k : Std.Usize) (x : Std.U8) (h : k.val < out.val.length) :
    Slice.update out k x ⦃ out' => (∀ n : Std.Usize, n.val = k.val + 1 →
      Wrote out k.val [UInt8.ofNat x.val] n out') ∧ out'.val.length = out.val.length ⦄ := by
  apply spec_mono (Slice.update_spec out k x (by simpa using h))
  intro out' ho
  refine ⟨?_, by rw [ho]; simp⟩
  intro n hn
  refine ⟨[x], rfl, by simpa using hn, ?_⟩
  rw [ho, Slice.set_val_eq, set_eq_put _ _ _ h]

/-! ## Length octets -/

theorem encodeLength_one (n : Nat) (h1 : 128 ≤ n) (h2 : n < 256) :
    encodeLength n = [0x81, UInt8.ofNat n] := by
  have : octetsToInteger [UInt8.ofNat n] = n := by
    simp [octetsToInteger, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h2]
  have hne : UInt8.ofNat n ≠ 0 := by
    intro h; rw [h] at this; simp [octetsToInteger] at this; omega
  have hb := bitLen_octets (UInt8.ofNat n) [] hne
  rw [this] at hb
  unfold encodeLength
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [hb]
  congr 1
  have := octets_roundtrip [UInt8.ofNat n]
  rwa [‹octetsToInteger _ = n›] at this

theorem encodeLength_two (n : Nat) (h1 : 256 ≤ n) (h2 : n < 65536) :
    encodeLength n = [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  have e : octetsToInteger [UInt8.ofNat (n / 256), UInt8.ofNat n] = n := by
    simp only [octetsToInteger, List.foldl_cons, List.foldl_nil, UInt8.toNat_ofNat']
    omega
  have hne : UInt8.ofNat (n / 256) ≠ 0 := by
    intro h
    have := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at this
    have : n / 256 % 2 ^ 8 = 0 := this
    omega
  have hb := bitLen_octets (UInt8.ofNat (n / 256)) [UInt8.ofNat n] hne
  rw [e] at hb
  have hr := octets_roundtrip [UInt8.ofNat (n / 256), UInt8.ofNat n]
  rw [e] at hr
  unfold encodeLength
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [hb]
  congr 1

theorem length_octets_spec (n : Std.Usize) (h : n.val < 65536) :
    der.length_octets n ⦃ k => k.val = (encodeLength n.val).length ∧ k.val ≤ 3 ⦄ := by
  unfold der.length_octets
  split
  · rename_i h1
    have : n.val < 128 := by scalar_tac
    rw [spec_ok]; simp [encodeLength, this]
  · rename_i h1
    have : 128 ≤ n.val := by scalar_tac
    split
    · rename_i h2
      rw [spec_ok, encodeLength_one _ this (by scalar_tac)]; simp
    · rename_i h2
      rw [spec_ok, encodeLength_two _ (by scalar_tac) h]; simp

theorem le_bytes_spec (x : Std.U64) :
    lift (core.num.U64.to_le_bytes x) ⦃ o => ∃ l : List Std.U8, ∃ a b : Std.U8,
      o.val = a :: b :: l ∧ a.val = x.val % 256 ∧ b.val = x.val / 256 % 256 ⦄ := by
  apply spec_mono (core.num.U64.to_le_bytes.step_spec x)
  intro o ho
  obtain ⟨y, hy⟩ : ∃ y : BitVec 56, y = (x.bv >>> 8).setWidth 56 := ⟨_, rfl⟩
  have h1 : ∃ l, x.bv.toLEBytes = x.bv.setWidth 8 :: y.setWidth 8 :: l := by
    subst hy
    rw [BitVec.toLEBytes, ite_eq_left (by norm_num), BitVec.toLEBytes, ite_eq_left (by norm_num)]
    exact ⟨_, rfl⟩
  obtain ⟨l, hl⟩ := h1
  rw [hl] at ho
  refine ⟨_, _, _, ho, ?_, ?_⟩
  · show (x.bv.setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth]; rfl
  · show (y.setWidth 8).toNat = _
    rw [hy, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by norm_num)]
    rfl

theorem write_length_spec (out : Slice Std.U8) (at' n : Std.Usize) (h : n.val < 65536)
    (hfit : at'.val + (encodeLength n.val).length ≤ out.val.length) :
    der.write_length out at' n ⦃ next out' =>
      Wrote out at'.val (encodeLength n.val) next out' ⦄ := by
  unfold der.write_length
  have hlb : out.val.length ≤ Usize.max := out.property
  step as ⟨i, hi⟩
  have hi' : i.val = n.val := by
    rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with le_bytes_spec i as ⟨o, l, a, b, ho, ha, hb⟩
  rw [hi'] at ha hb
  have g0 : ∀ h', o.val[0]'h' = a := by intro h'; simp [ho]
  have g1 : ∀ h', o.val[1]'h' = b := by intro h'; simp [ho]
  by_cases h1 : n.val < 128
  · rw [ite_eq_left (show n < 128#usize by scalar_tac)]
    have e : encodeLength n.val = [UInt8.ofNat n.val] := by simp [encodeLength, h1]
    rw [e] at hfit ⊢
    simp only [List.length_cons, List.length_nil] at hfit
    step as ⟨i1, hi1⟩
    step with wrote_one out at' i1 (by omega) as ⟨o1, w1, _⟩
    step as ⟨i2, hi2⟩
    have hi1' : i1 = a := by rw [hi1]; exact g0 _
    have := w1 i2 hi2
    rwa [hi1', ha, Nat.mod_eq_of_lt (by omega)] at this
  rw [ite_eq_right (show ¬ n < 128#usize by scalar_tac)]
  by_cases h2 : n.val < 256
  · rw [ite_eq_left (show n < 256#usize by scalar_tac)]
    rw [encodeLength_one _ (by omega) h2] at hfit ⊢
    simp only [List.length_cons, List.length_nil] at hfit
    step with wrote_one out at' 129#u8 (by omega) as ⟨o1, w1, l1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with wrote_one o1 i2 i1 (by omega) as ⟨o2, w2, _⟩
    step as ⟨i3, hi3⟩
    have hi1' : i1 = a := by rw [hi1]; exact g0 _
    have t := (w1 i2 hi2).trans (w2 i3 (by omega)) (by simp; omega)
    rwa [hi1', ha, Nat.mod_eq_of_lt h2] at t
  rw [ite_eq_right (show ¬ n < 256#usize by scalar_tac)]
  rw [encodeLength_two _ (by omega) h] at hfit ⊢
  simp only [List.length_cons, List.length_nil] at hfit
  step with wrote_one out at' 130#u8 (by omega) as ⟨o1, w1, l1⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with wrote_one o1 i2 i1 (by omega) as ⟨o2, w2, l2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with wrote_one o2 i4 i3 (by omega) as ⟨o3, w3, _⟩
  step as ⟨i5, hi5⟩
  have hi1' : i1 = b := by rw [hi1]; exact g1 _
  have hi3' : i3 = a := by rw [hi3]; exact g0 _
  have t := ((w1 i2 hi2).trans (w2 i4 (by omega)) (by simp; omega)).trans (w3 i5 (by omega))
    (by simp; omega)
  have ea : UInt8.ofNat (n.val % 256) = UInt8.ofNat n.val := by
    apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']
  rw [hi1', hi3', ha, hb, Nat.mod_eq_of_lt (show n.val / 256 < 256 by omega), ea] at t
  simpa using t

/-! ## One integer -/

/-- The value of a big-endian octet slice. -/
def natOf (value : Slice Std.U8) : Nat := octetsToInteger (toBytes value)

/-- What `integer_span` returns: where the contents start, and whether a zero octet goes first. -/
def SpanOf (value : Slice Std.U8) (first : Nat) (pad : Bool) : Prop :=
  first < value.val.length ∧
    encodeIntegerContents (natOf value) =
      (if pad then [0] else []) ++ (toBytes value).drop first

theorem octets_drop_zeros (l : Bytes) (k : Nat) (hk : k ≤ l.length)
    (h : ∀ j, (hj : j < k) → l[j]'(by omega) = 0) :
    octetsToInteger l = octetsToInteger (l.drop k) := by
  have : l = List.replicate k 0 ++ l.drop k := by
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      by_cases hj : j < k
      · rw [List.getElem_append_left (by simpa using hj), h j hj]; simp
      · rw [List.getElem_append_right (by simpa using hj)]
        simp only [List.length_replicate, List.getElem_drop]
        congr 1; omega
  conv_lhs => rw [this]
  exact octets_zero_append _ _

theorem integer_span_spec (value : Slice Std.U8) (hne : 0 < value.val.length) :
    der.integer_span value ⦃ first pad => SpanOf value first.val pad ⦄ := by
  unfold der.integer_span
  have hlb : value.val.length ≤ Usize.max := value.property
  have hL := toBytes_len value
  have key : der.integer_span_loop value 0#usize ⦃ first =>
      first.val < value.val.length ∧
      (∀ j, (hj : j < value.val.length) → j < first.val → (value.val[j]).val = 0) ∧
      ∀ hf : first.val < value.val.length, (value.val[first.val]).val ≠ 0 ∨
        first.val + 1 = value.val.length ⦄ := by
    unfold der.integer_span_loop
    apply loop.spec_decr_nat (fun (y : Std.Usize) => value.val.length - y.val)
      (fun y => y.val < value.val.length ∧
        ∀ j, (hj : j < value.val.length) → j < y.val → (value.val[j]).val = 0)
    · rintro f ⟨hf, hz⟩
      unfold der.integer_span_loop.body
      step as ⟨i, hi⟩
      by_cases h1 : i.val < value.val.length
      · rw [ite_eq_left (show i < value.len by scalar_tac)]
        step as ⟨x, hx⟩
        by_cases h2 : x.val = 0
        · rw [ite_eq_left (show x = 0#u8 by scalar_tac), spec_ok]
          refine ⟨h1, ?_, by omega⟩
          intro j hj hjf
          by_cases hjf' : j < f.val
          · exact hz j hj hjf'
          · have : j = f.val := by omega
            subst this
            rw [← hx]; exact h2
        · rw [ite_eq_right (show ¬ x = 0#u8 by scalar_tac), spec_ok]
          exact ⟨hf, hz, fun _ => Or.inl (by rw [← hx]; exact h2)⟩
      · rw [ite_eq_right (show ¬ i < value.len by scalar_tac), spec_ok]
        exact ⟨hf, hz, fun _ => Or.inr (by omega)⟩
    · exact ⟨by simpa using hne, by intro j _ h; simp at h⟩
  step with key as ⟨first, hf, hz, hlast⟩
  step as ⟨x, hx⟩
  refine ⟨hf, ?_⟩
  have hd := drop_cons value first.val hf
  rw [← hx] at hd
  have hN : natOf value = octetsToInteger ((toBytes value).drop first.val) := by
    apply octets_drop_zeros _ _ (by omega)
    intro j hj
    rw [toBytes_get _ _ (by omega)]
    exact (eq0 _).mpr (hz j (by omega) hj)
  rw [hN, hd]
  by_cases h0 : x.val = 0
  · have h1 := (hlast hf).resolve_left (by rw [← hx]; simpa using h0)
    have : (toBytes value).drop (first.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, (eq0 x).mpr h0, show octetsToInteger [(0 : UInt8)] = 0 from rfl, contents_zero]
    have : ¬ (x ≥ 128#u8) := by scalar_tac
    simp [this]
  · rw [contents_of_nonzero _ _ (fun h => h0 ((eq0 x).mp h))]
    by_cases h8 : 128 ≤ x.val
    · have : x ≥ 128#u8 := by scalar_tac
      rw [ite_eq_left ((ge128 x).mpr h8)]
      simp [this]
    · have : ¬ (x ≥ 128#u8) := by scalar_tac
      rw [ite_eq_right (fun h => h8 ((ge128 x).mp h))]
      simp [this]

/-- The encoding of one INTEGER. -/
def encInt (value : Slice Std.U8) : Bytes := tlv 0x02 (encodeIntegerContents (natOf value))

theorem span_contents {value : Slice Std.U8} {first : Nat} {pad : Bool}
    (h : SpanOf value first pad) :
    (encodeIntegerContents (natOf value)).length =
      value.val.length - first + (if pad then 1 else 0) := by
  rw [h.2, List.length_append, List.length_drop, toBytes_len]
  cases pad <;> simp
  omega

theorem integer_length_spec (value : Slice Std.U8) (hne : 0 < value.val.length)
    (hle : value.val.length ≤ 32000) :
    der.integer_length value ⦃ n => n.val = (encInt value).length ∧ n.val ≤ 32005 ⦄ := by
  unfold der.integer_length
  step with integer_span_spec value hne as ⟨first, pad, hs⟩
  have hc := span_contents hs
  have hf := hs.1
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = value.val.length - first.val := by rw [hi1]; simp
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = if pad then 1 else 0 := by rw [hi2]; cases pad <;> simp
  have : i2.val ≤ 1 := by rw [hi2']; split <;> omega
  step as ⟨contents, hcont⟩
  rw [hi1', hi2', ← hc] at hcont
  step with length_octets_spec contents (by omega) as ⟨i3, hi3, hi3'⟩
  step as ⟨i4, hi4⟩
  step as ⟨r, hr⟩
  constructor
  · rw [encInt, tlv, List.length_cons, List.length_append, ← hcont, ← hi3]; omega
  · omega

theorem write_integer_spec (out : Slice Std.U8) (at' : Std.Usize) (value : Slice Std.U8)
    (hne : 0 < value.val.length) (hle : value.val.length ≤ 32000)
    (hfit : at'.val + (encInt value).length ≤ out.val.length) :
    der.write_integer out at' value ⦃ next out' =>
      Wrote out at'.val (encInt value) next out' ⦄ := by
  unfold der.write_integer
  have hlb : out.val.length ≤ Usize.max := out.property
  step with integer_span_spec value hne as ⟨first, pad, hs⟩
  have hc := span_contents hs
  have hf := hs.1
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = value.val.length - first.val := by rw [hi1]; simp
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = if pad then 1 else 0 := by rw [hi2]; cases pad <;> simp
  have : i2.val ≤ 1 := by rw [hi2']; split <;> omega
  step as ⟨contents, hcont⟩
  rw [hi1', hi2', ← hc] at hcont
  have hE : encInt value =
      [UInt8.ofNat der.TAG_INTEGER.val] ++ encodeLength contents.val ++
        ((if pad then [0] else []) ++ (toBytes value).drop first.val) := by
    rw [encInt, tlv, hcont, hs.2]
    simp [der.TAG_INTEGER]
  rw [hE] at hfit ⊢
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop,
    toBytes_len] at hfit
  step with wrote_one out at' der.TAG_INTEGER (by omega) as ⟨o1, w1, l1⟩
  step as ⟨i3, hi3⟩
  step with write_length_spec o1 i3 contents (by omega) (by omega) as ⟨next, o2, w2⟩
  have w12 := (w1 i3 hi3).trans w2 (by simp; omega)
  have l2 := w12.length (by simp; omega)
  have n2 : next.val = at'.val + 1 + (encodeLength contents.val).length := by
    obtain ⟨_, _, hn, _⟩ := w2; rw [hn, hi3]
  -- the padding octet
  have pad_spec : (if pad = true then do
        let s ← Slice.update o2 next 0#u8
        let next2 ← next + 1#usize
        ok (s, next2)
      else ok (o2, next)) ⦃ o3 next1 =>
        Wrote out at'.val ([UInt8.ofNat der.TAG_INTEGER.val] ++ encodeLength contents.val ++
          (if pad then [0] else [])) next1 o3 ⦄ := by
    cases pad with
    | false =>
      simp only [Bool.false_eq_true, ite_false, spec_ok, List.append_nil]
      exact w12
    | true =>
      simp only [ite_true] at hfit ⊢
      simp only [List.length_cons, List.length_nil] at hfit
      step with wrote_one o2 next 0#u8 (by omega) as ⟨o3, w3, _⟩
      step as ⟨n3, hn3⟩
      exact w12.trans (w3 n3 hn3) (by simp; omega)
  step with pad_spec as ⟨o3, next1, w3⟩
  have l3 := w3.length (by simp; omega)
  have n3 : next1.val = at'.val + 1 + (encodeLength contents.val).length +
      (if pad then [(0 : UInt8)] else []).length := by
    obtain ⟨_, _, hn, _⟩ := w3; rw [hn]; simp; omega
  -- the copy loop
  unfold der.write_integer_loop
  apply loop.spec_decr_nat
    (fun (y : Slice Std.U8 × Std.Usize × Std.Usize) => value.val.length - y.2.2.val)
    (fun y => first.val ≤ y.2.2.val ∧ y.2.2.val ≤ value.val.length ∧
      y.2.1.val = next1.val + (y.2.2.val - first.val) ∧
      Wrote o3 next1.val (((toBytes value).drop first.val).take (y.2.2.val - first.val))
        y.2.1 y.1)
  · rintro ⟨o, n, i⟩ ⟨h1, h2, hn, w⟩
    simp only at h1 h2 hn w ⊢
    unfold der.write_integer_loop.body
    have hlv : value.val.length ≤ Usize.max := value.property
    have lo := w.length (by simp only [List.length_take, List.length_drop, toBytes_len]; omega)
    dsimp only
    by_cases hlt : i.val < value.val.length
    · rw [ite_eq_left (show i < value.len by scalar_tac)]
      step as ⟨x, hx⟩
      step with wrote_one o n x (by omega) as ⟨o', w', _⟩
      step as ⟨n', hn'⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      have := w.trans (w' n' hn')
        (by simp only [List.length_take, List.length_drop, toBytes_len]; omega)
      rw [show i'.val - first.val = (i.val - first.val) + 1 by omega, List.take_add_one,
        List.getElem?_drop, show first.val + (i.val - first.val) = i.val by omega,
        List.getElem?_eq_getElem (by rw [toBytes_len]; exact hlt), toBytes_get _ _ hlt, ← hx]
      exact this
    · rw [ite_eq_right (show ¬ i < value.len by scalar_tac), spec_ok]
      have : i.val = value.val.length := by omega
      rw [List.take_of_length_le (by rw [List.length_drop, toBytes_len]; omega)] at w
      have t := w3.trans w (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [← List.append_assoc]
      exact t
  · refine ⟨le_refl _, hf.le, by simp, ?_⟩
    simp only [Nat.sub_self, List.take_zero]
    exact ⟨[], rfl, by simp, (put_nil _ _).symm⟩

/-! ## The signature -/

theorem is_empty_spec (s : Slice Std.U8) :
    core.slice.Slice.is_empty s ⦃ b => b = decide (s.val.length = 0) ⦄ := by
  unfold core.slice.Slice.is_empty
  simp [spec_ok]

/-- **`encode_signature` is the specification's DER encoder**: for two big-endian integers of 1 to
32,000 octets it writes the encoding of `(r, s)` to the front of the buffer, leaves the rest, and
returns the encoding's length. It refuses a buffer shorter than the encoding and leaves it
unchanged. -/
theorem encode_signature_spec (r s out : Slice Std.U8)
    (hr0 : 0 < r.val.length) (hr : r.val.length ≤ 32000)
    (hs0 : 0 < s.val.length) (hs : s.val.length ≤ 32000) :
    der.encode_signature r s out ⦃ res out' =>
      match res with
      | .Ok n => Wrote out 0 (encodeSignature ⟨natOf r, natOf s⟩) n out' ∧
          n.val = (encodeSignature ⟨natOf r, natOf s⟩).length ∧ n.val ≤ out.val.length
      | .Err e => e = .BufferTooShort ∧ out' = out ∧
          out.val.length < (encodeSignature ⟨natOf r, natOf s⟩).length ⦄ := by
  unfold der.encode_signature
  have hlb : out.val.length ≤ Usize.max := out.property
  step with is_empty_spec r as ⟨b, hb⟩
  step
  step with is_empty_spec s as ⟨b1, hb1⟩
  step
  step with integer_length_spec r hr0 hr as ⟨i, hi, hi'⟩
  step with integer_length_spec s hs0 hs as ⟨i1, hi1, hi1'⟩
  step as ⟨contents, hc⟩
  step with length_octets_spec contents (by omega) as ⟨i2, hi2, hi2'⟩
  step as ⟨i3, hi3⟩
  step as ⟨total, ht⟩
  have hE : encodeSignature ⟨natOf r, natOf s⟩ =
      [UInt8.ofNat der.TAG_SEQUENCE.val] ++ encodeLength contents.val ++ encInt r ++ encInt s := by
    rw [encodeSignature, tlv]
    show _ :: (encodeLength (encInt r ++ encInt s).length ++ (encInt r ++ encInt s)) = _
    rw [List.length_append, ← hi, ← hi1, ← hc]
    simp [der.TAG_SEQUENCE]
  have hlen : (encodeSignature ⟨natOf r, natOf s⟩).length = total.val := by
    rw [hE]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [ite_eq_right (show ¬ contents > 65535#usize by scalar_tac)]
  by_cases hshort : out.val.length < total.val
  · rw [ite_eq_left (show out.len < total by scalar_tac), spec_ok]
    exact ⟨rfl, rfl, by omega⟩
  rw [ite_eq_right (show ¬ out.len < total by scalar_tac)]
  step with wrote_one out 0#usize der.TAG_SEQUENCE (by simp; omega) as ⟨o1, w1, l1⟩
  step with write_length_spec o1 1#usize contents (by omega) (by simp; omega) as ⟨at1, o2, w2⟩
  have t2 := (w1 1#usize (by simp)).trans w2 (by simp; omega)
  have l2 := t2.length (by simp; omega)
  have n2 : at1.val = 1 + (encodeLength contents.val).length := by
    obtain ⟨_, _, hn, _⟩ := w2; rw [hn]
  step with write_integer_spec o2 at1 r hr0 hr (by omega) as ⟨at2, o3, w3⟩
  have t3 := t2.trans w3 (by simp; omega)
  have l3 := t3.length (by simp; omega)
  have n3 : at2.val = at1.val + (encInt r).length := by obtain ⟨_, _, hn, _⟩ := w3; exact hn
  step with write_integer_spec o3 at2 s hs0 hs (by omega) as ⟨at3, o4, w4⟩
  have t4 := t3.trans w4 (by simp; omega)
  have n4 : at3.val = at2.val + (encInt s).length := by obtain ⟨_, _, hn, _⟩ := w4; exact hn
  have e : at3 = total := by apply UScalar.eq_of_val_eq; omega
  step
  rw [← hE, e] at t4
  exact ⟨by simpa using t4, hlen.symm, by omega⟩

end ecc_ecdsa.Der
