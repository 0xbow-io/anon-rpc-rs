/-
The field for the 32-bit ARM build (Android's armv7): each public function's theorem, written out.

armv7 compiles the host's `limbs::mac` and `safegcd::product`, multiplies with the loops of `mont`
at every limb count, and squares and subtracts straight-line at six limbs only. `Armv7Words.lean`
proves `mont`'s three functions, and `Armv7Carried.lean` carries the host's proofs of the rest of
the crate over to the 32-bit ARM extraction. The statements below are that result, read and
checked as any other: every code name in them is `ecc_field.armv7`'s, the extraction for
`armv7-linux-androideabi`, and `Repr`, `Valid` and the specification are the ones the host's
theorems use.
-/
import EccField.Proofs.Armv7Carried

open Aeneas Aeneas.Std Result

namespace ecc_field.armv7.CarryOver

open Ecc.Spec

/-- `Modulus::new` returns normally for an odd `p ≥ 3` of `1` to `64` limbs that fills its top
limb, and its constants are valid. -/
theorem new_spec {N : Std.Usize} (p : Array Std.U64 N) (hN : 0 < N.val) (hN64 : N.val ≤ 64)
    (hodd : val p % 2 = 1) (hp3 : 3 ≤ val p) (htop : 2^(64*(N.val - 1)) ≤ val p) :
    modulus.Modulus.new p ⦃ m => m.p = p ∧ Valid m ⦄ :=
  ecc_field.armv7.new_spec p hN hN64 hodd hp3 htop

/-- `Modulus::<4>::invert`, which the curve crates with their own field representation call, is
`value^(p-2) mod p` for a valid prime modulus and `value < p`. -/
theorem modulus4_invert_spec (m : modulus.Modulus 4#usize) (hv : Valid m) (hprime : (val m.p).Prime)
    (value : Array Std.U64 4#usize) (hvalue : val value < val m.p) :
    modulus.Modulus4.invert m value ⦃ r => val r = val value ^ (val m.p - 2) % val m.p ⦄ :=
  ecc_field.armv7.modulus4_invert_spec m hv hprime value hvalue

/-- **`Modulus::new_public`** returns a valid modulus for every odd `p ≥ 3` of `1` to `128` limbs,
whatever its top limbs, and `None` for every other `p`. -/
theorem new_public_spec {N : Std.Usize} (p : Array Std.U64 N) (hN : 0 < N.val)
    (hN128 : N.val ≤ 128) :
    public.Modulus.new_public p ⦃ r => match r with
      | none => ¬ (val p % 2 = 1 ∧ 3 ≤ val p)
      | some m => m.p = p ∧ Valid m ⦄ :=
  ecc_field.armv7.new_public_spec p hN hN128

/-- **`Modulus::pow_public`** returns `base^exponent mod p` for `base` below `p`, the value
RSAVP1 takes, and `None` for any other `base`. -/
theorem pow_public_spec {N : Std.Usize} (m : modulus.Modulus N) (hv : Valid m)
    (base exponent : Array Std.U64 N) :
    public.Modulus.pow_public m base exponent ⦃ r => match r with
      | none => val m.p ≤ val base
      | some x => val base < val m.p ∧ val x = val base ^ val exponent % val m.p ⦄ :=
  ecc_field.armv7.pow_public_spec m hv base exponent

/-- **`pow_vartime`** returns `base^exponent mod p` for an odd `p ≥ 3` and `base` below it, and
`None` for every other `p` and `base`. -/
theorem wide_pow_vartime_spec {N : Std.Usize} (W : Std.Usize) (p base exponent : Array Std.U64 N)
    (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hN128 : N.val ≤ 128) (hW : W.val = 2 * N.val) :
    wide.pow_vartime W p base exponent ⦃ r => match r with
      | none => ¬ (val p % 2 = 1 ∧ 3 ≤ val p ∧ val base < val p)
      | some x => val p % 2 = 1 ∧ 3 ≤ val p ∧ val base < val p ∧
          val x = val base ^ val exponent % val p ⦄ :=
  ecc_field.armv7.wide_pow_vartime_spec W p base exponent h8 hN hN128 hW

/-- **`mont_mul`** of `pow_vartime` is Montgomery's product `a b R^-1 mod p`, as
`public_mul_spec` states it. -/
theorem wide_mont_mul_spec {N : Std.Usize} (W : Std.Usize) (a b p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (ha : val a < val p) :
    wide.mont_mul W a b p inv ⦃ r => val r < val p ∧ val r * R N % val p = val a * val b % val p ⦄ :=
  ecc_field.armv7.wide_mont_mul_spec W a b p inv h8 hN hW hinv ha

/-- **`mont_square`** is `public_mul_spec`'s statement with `b = a`. -/
theorem wide_mont_square_spec {N : Std.Usize} (W : Std.Usize) (a p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (ha : val a < val p) :
    wide.mont_square W a p inv ⦃ r => val r < val p ∧ val r * R N % val p = val a * val a % val p ⦄ :=
  ecc_field.armv7.wide_mont_square_spec W a p inv h8 hN hW hinv ha

section
variable {F : Type} {N : Std.Usize} (inst : element.FieldParams F N) (m : modulus.Modulus N)
  (hm : inst.MODULUS = ok m) (hv : Valid m) [NeZero (val m.p)]

include hm hv in
/-- `Fe::add` is the specification's addition. -/
theorem fe_add_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.add inst x y ⦃ z => Repr m z (a + b) ⦄ :=
  ecc_field.armv7.fe_add_spec inst m hm hv x y a b hx hy

include hm hv in
/-- `Fe::double` is the specification's `a + a`. -/
theorem fe_double_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.double inst x ⦃ z => Repr m z (a + a) ⦄ :=
  ecc_field.armv7.fe_double_spec inst m hm hv x a hx

include hm hv in
/-- `Fe::sub` is the specification's subtraction. -/
theorem fe_sub_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.sub inst x y ⦃ z => Repr m z (a - b) ⦄ :=
  ecc_field.armv7.fe_sub_spec inst m hm hv x y a b hx hy

include hm hv in
/-- `Fe::neg` is the specification's negation. -/
theorem fe_neg_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.neg inst x ⦃ z => Repr m z (-a) ⦄ :=
  ecc_field.armv7.fe_neg_spec inst m hm hv x a hx

include hm hv in
/-- `Fe::mul` is the specification's multiplication. -/
theorem fe_mul_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.mul inst x y ⦃ z => Repr m z (a * b) ⦄ :=
  ecc_field.armv7.fe_mul_spec inst m hm hv x y a b hx hy

include hm hv in
/-- `Fe::square` is the specification's `a a`. -/
theorem fe_square_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.square inst x ⦃ z => Repr m z (a * a) ⦄ :=
  ecc_field.armv7.fe_square_spec inst m hm hv x a hx

include hm hv in
/-- `Fe::pow_vartime` is the specification's power by the exponent's value. -/
theorem fe_pow_vartime_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a)
    (exponent : Array Std.U64 N) :
    element.Fe.pow_vartime inst x exponent ⦃ z => Repr m z (Fp.pow a (val exponent)) ⦄ :=
  ecc_field.armv7.fe_pow_vartime_spec inst m hm hv x a hx exponent

include hm hv in
/-- `Fe::invert` is the specification's inverse for a prime modulus, zero included: by Fermat's
little theorem above six limbs, by the seven-limb safegcd at five or six, which
`safegcd_bound_six` shows finishes in 885 steps, and by the five-limb one at four or fewer, which
`safegcd_bound` shows finishes in 590. -/
theorem fe_invert_spec (hprime : (val m.p).Prime)
    (x : element.Fe F N) (a : Fp (val m.p))
    (hx : Repr m x a) : element.Fe.invert inst x ⦃ z => Repr m z (Fp.inv a) ⦄ :=
  ecc_field.armv7.fe_invert_spec inst m hm hv hprime x a hx

/-- `Fe::select`: `a` where the mask is zero, `b` where it is all ones. -/
theorem fe_select_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) (c : ct_choice.choice.Choice) (hc : IsMask c) :
    element.Fe.select inst x y c ⦃ z => Repr m z (if c.val = 0 then a else b) ⦄ :=
  ecc_field.armv7.fe_select_spec inst m x y a b hx hy c hc

include hv in
/-- `Fe::is_zero`: a mask, nonzero exactly for zero. -/
theorem fe_is_zero_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.is_zero inst x ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ :=
  ecc_field.armv7.fe_is_zero_spec inst m hv x a hx

include hv in
/-- `Fe::ct_eq`: a mask, nonzero exactly for equal elements. -/
theorem fe_ct_eq_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) :
    element.Fe.ct_eq inst x y ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ :=
  ecc_field.armv7.fe_ct_eq_spec inst m hv x y a b hx hy

include hv in
/-- `Fe::eq_vartime`: `true` exactly for equal elements. -/
theorem fe_eq_vartime_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) :
    element.Fe.eq_vartime inst x y ⦃ r => (r = true ↔ a = b) ⦄ :=
  ecc_field.armv7.fe_eq_vartime_spec inst m hv x y a b hx hy

include hm hv in
/-- `Fe::is_odd`: a mask, nonzero exactly when the value is odd. -/
theorem fe_is_odd_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.is_odd inst x ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a.val % 2 = 1) ⦄ :=
  ecc_field.armv7.fe_is_odd_spec inst m hm hv x a hx

include hm hv in
/-- `Fe::from_canonical`: the element of a value below `p`, and a mask that says whether it was;
zero for a value not below `p`. -/
theorem fe_from_canonical_spec (value : Array Std.U64 N) :
    element.Fe.from_canonical inst value ⦃ r => IsMask r.2 ∧ (r.2.val ≠ 0 ↔ val value < val m.p) ∧
      Repr m r.1 (if val value < val m.p then Fp.ofNat (val value) else 0) ⦄ :=
  ecc_field.armv7.fe_from_canonical_spec inst m hm hv value

include hm hv in
/-- `Fe::from_canonical_const`: the element of a value below `p`. -/
theorem fe_from_canonical_const_spec (value : Array Std.U64 N) (hval : val value < val m.p) :
    element.Fe.from_canonical_const inst value ⦃ x => Repr m x (Fp.ofNat (val value)) ⦄ :=
  ecc_field.armv7.fe_from_canonical_const_spec inst m hm hv value hval

include hm hv in
/-- `Fe::from_limbs_reduced`: the element of any `N` limbs, reduced modulo `p`. -/
theorem fe_from_limbs_reduced_spec (value : Array Std.U64 N) :
    element.Fe.from_limbs_reduced inst value ⦃ x => Repr m x (Fp.ofNat (val value)) ⦄ :=
  ecc_field.armv7.fe_from_limbs_reduced_spec inst m hm hv value

include hm in
/-- `Fe::from_montgomery_form`: the element whose Montgomery form `a R mod p` is a value below
`p`, and a mask that says whether it was; zero for a value not below `p`. -/
theorem fe_from_montgomery_form_spec (value : Array Std.U64 N) :
    element.Fe.from_montgomery_form inst value ⦃ r => IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ val value < val m.p) ∧
      val r.1.limbs = (if val value < val m.p then val value else 0) ∧
      ∀ a : Fp (val m.p), a.val * R N % val m.p = (if val value < val m.p then val value else 0) →
        Repr m r.1 a ⦄ :=
  ecc_field.armv7.fe_from_montgomery_form_spec inst m hm value

include hm hv in
/-- `Fe::to_canonical`: the value the element stands for. -/
theorem fe_to_canonical_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.to_canonical inst x ⦃ v => val v = a.val ⦄ :=
  ecc_field.armv7.fe_to_canonical_spec inst m hm hv x a hx

include hm hv in
/-- `Fe::from_be_bytes`: the element of SEC 1's integer of `8 N` big-endian octets, with a mask
that says whether it is below `p`, as SEC 1 v2.0 §2.3.6 asks. -/
theorem fe_from_be_bytes_spec (bytes : Slice Std.U8) (hlen : bytes.val.length = 8 * N.val) :
    element.Fe.from_be_bytes inst bytes ⦃ r => IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ octetsToInteger (toBytes bytes) < val m.p) ∧
      Repr m r.1 (if octetsToInteger (toBytes bytes) < val m.p
        then Fp.ofNat (octetsToInteger (toBytes bytes)) else 0) ⦄ :=
  ecc_field.armv7.fe_from_be_bytes_spec inst m hm hv bytes hlen

include hm hv in
/-- `Fe::write_be_bytes`: SEC 1's `8 N` octets of the element's value (SEC 1 v2.0 §2.3.5 at
`mlen = 8 N`). -/
theorem fe_write_be_bytes_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a)
    (out : Slice Std.U8) (hlen : out.val.length = 8 * N.val) :
    element.Fe.write_be_bytes inst x out ⦃ s => toBytes s = integerToOctets a.val (8 * N.val) ⦄ :=
  ecc_field.armv7.fe_write_be_bytes_spec inst m hm hv x a hx out hlen

end

/-- `limbs_from_le_bytes`: SEC 1's integer of `8 N` octets in reverse order, the integer of `8 N`
little-endian octets. -/
theorem limbs_from_le_bytes_spec {N : Std.Usize} (bytes : Slice Std.U8)
    (hlen : bytes.val.length = 8 * N.val) :
    le_bytes.limbs_from_le_bytes N bytes ⦃ r =>
      val r = octetsToInteger (toBytes bytes).reverse ⦄ :=
  ecc_field.armv7.limbs_from_le_bytes_spec bytes hlen

/-- `limbs_to_le_bytes`: SEC 1's `8 N` octets of the value in reverse order. -/
theorem limbs_to_le_bytes_spec {N : Std.Usize} (value : Array Std.U64 N) (out : Slice Std.U8)
    (hlen : out.val.length = 8 * N.val) :
    le_bytes.limbs_to_le_bytes value out ⦃ s =>
      toBytes s = (integerToOctets (val value) (8 * N.val)).reverse ⦄ :=
  ecc_field.armv7.limbs_to_le_bytes_spec value out hlen

end ecc_field.armv7.CarryOver
