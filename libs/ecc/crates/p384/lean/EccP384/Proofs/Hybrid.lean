/-
`src/hybrid.rs`'s `GENERATOR`, `exp` and `element_to_shared_secret` against the P-384 nominal
group of `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1 (`P384.nominalGroup`). `exp` takes the
fixed-base comb when the element is the generator's encoding and the variable-base ladder
otherwise, and both are scalar multiplication, so it returns the group's `Exp`, with an error
exactly where the group has one. On a valid element a scalar in `[1, n − 1]` never gives the
identity, because the curve's group has prime order `n` (`smul_ne_infinity`), so `exp` succeeds.
-/
import EccP384.Proofs.Ecdh
import EccP384.Proofs.Sec1
import EccP384.Proofs.MulBase
import EccP384.Proofs.Card
import EccP384.Proofs.HybridScalar
import EccField.Proofs.Octets

open Aeneas Aeneas.Std Result WP
open Ecc.Spec
open EccP384.Curve

namespace ecc_p384

theorem octs_length {n : Std.Usize} (a : Array Std.U8 n) : (octs a).length = n.val := by
  simp [octs]

theorem ofNat_u8_injective : Function.Injective fun b : Std.U8 => UInt8.ofNat b.val := by
  intro a b h
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  have ha := a.hBounds; have hb := b.hBounds
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem octs_injective {n : Std.Usize} : Function.Injective (octs (N := n)) := by
  intro a b h
  exact (Array.eq_iff _ _).mpr (List.map_injective_iff.mpr ofNat_u8_injective (a₁ := a.val) (a₂ := b.val) h)

/-! ## Decoding -/

/-- The point an element encodes: SEC 1 §2.3.4 decoding of exactly `Nelem` octets. -/
def elementPoint (e : Bytes) : Option (Point P384.curve.F) :=
  if e.length = 97 then P384.curve.decodePoint? e else none

theorem elementPoint_onCurve {e : Bytes} {P : Point P384.curve.F} (h : elementPoint e = some P) :
    OnC P := by
  unfold elementPoint at h
  split_ifs at h
  exact decodePoint_onCurve h

theorem elementPoint_ne_infinity {e : Bytes} : elementPoint e ≠ some .infinity := by
  intro h
  unfold elementPoint at h
  split_ifs at h with hl
  rcases e with _ | ⟨t, XY⟩
  · simp at hl
  · rw [decode_uncompressed _ _ (by simpa using hl)] at h
    split_ifs at h
    unfold Curve.partialPublicKeyValidation at h
    split at h
    · rename_i h'; cases h'
    · split_ifs at h
      cases h

theorem nelem_len : 2 * P384.curve.fieldLen + 1 = 97 := by rw [fieldLen_eq]

/-- The group's `Exp` through `elementPoint`. -/
theorem group_exp_eq (e : Bytes) (x : Nat) :
    P384.nominalGroup.exp e x =
      match elementPoint e with
      | none => none
      | some P =>
        match P384.curve.smul x P with
        | .infinity => none
        | Q => some (P384.curve.encodePoint false Q) := by
  unfold elementPoint P384.nominalGroup NominalGroup.ofCurve
  dsimp only
  rw [nelem_len]
  generalize (if e.length = 97 then P384.curve.decodePoint? e else none) = d
  cases d with
  | none => rfl
  | some P => dsimp only; generalize P384.curve.smul x P = q; cases q <;> rfl

theorem group_ess_eq (e : Bytes) :
    P384.nominalGroup.elementToSharedSecret e =
      match elementPoint e with
      | some (.affine x _) => some (Fp.toOctets x)
      | _ => none := by
  unfold elementPoint P384.nominalGroup NominalGroup.ofCurve
  dsimp only
  rw [nelem_len]
  generalize (if e.length = 97 then P384.curve.decodePoint? e else none) = d
  rcases d with _ | (_ | _) <;> rfl

theorem nelem_spec : hybrid.NELEM ⦃ n => n.val = 97 ⦄ := by
  unfold hybrid.NELEM sec1.UNCOMPRESSED_BYTES field.FIELD_BYTES
  step*

/-- The length check `element.len() != NELEM`. -/
theorem nelem_ne (element : Slice Std.U8) (n : Std.Usize) (hn : n.val = 97) :
    (element.len != n) = true ↔ element.length ≠ 97 := by
  rw [bne_iff_ne, ne_eq, ne_eq, not_iff_not, UScalar.eq_equiv, Slice.len_val, hn]

/-- `decode_element` returns the element's point, and an error exactly where it has none. -/
theorem decode_element_spec (element : Slice Std.U8) :
    hybrid.decode_element element ⦃ r =>
      AffRes r (elementPoint (_root_.ecc_field.toBytes element)) ⦄ := by
  have hlen : (_root_.ecc_field.toBytes element).length = element.length := by
    simp [_root_.ecc_field.toBytes]
  unfold hybrid.decode_element
  step with nelem_spec as ⟨n, hn⟩
  split
  · rename_i h
    rw [WP.spec_ok, elementPoint, ite_eq_right (by
      rw [hlen]; exact (nelem_ne element n hn).mp h)]
    exact ⟨_, rfl⟩
  · rename_i h
    have h97 : element.length = 97 := not_not.mp (fun h' => h ((nelem_ne element n hn).mpr h'))
    step with from_sec1_spec element as ⟨r, hr⟩
    have hep : elementPoint (_root_.ecc_field.toBytes element) =
        P384.curve.decodePoint? (_root_.ecc_field.toBytes element) := by
      rw [elementPoint, ite_eq_left (by rw [hlen, h97])]
    have hne := elementPoint_ne_infinity (e := _root_.ecc_field.toBytes element)
    rw [← hep] at hr
    cases hP : elementPoint (_root_.ecc_field.toBytes element) with
    | none =>
      rw [hP] at hr
      obtain ⟨e, rfl⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      step*
      exact ⟨_, rfl⟩
    | some P =>
      rw [hP] at hr hne
      obtain ⟨q, rfl, hq⟩ := hr
      cases q with
      | Identity => exact absurd (congrArg some hq) hne
      | Affine ap =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        exact ⟨ap, rfl, hq⟩

/-! ## The generator -/

theorem val_GX : _root_.ecc_field.val (Array.make 6#usize [
      4203087948775033527#u64, 6125724927633205612#u64,
      6482722621138151992#u64, 7934563412932533144#u64,
      10282218360005504372#u64, 12288012358878168375#u64
      ]) = P384.gx := by decide +kernel

theorem val_GY : _root_.ecc_field.val (Array.make 6#usize [
      8809917716911230559#u64, 747793036959711645#u64,
      16850834916486723776#u64, 17938995913990739068#u64,
      6745997240412855337#u64, 3897828414440483951#u64
      ]) = P384.gy := by decide +kernel

/-- **`GENERATOR` is the group's basis element `g`**, the uncompressed encoding of SP 800-186
§3.2.1's base point. -/
theorem generator_spec : hybrid.GENERATOR ⦃ g => octs g = P384.nominalGroup.g ⦄ := by
  unfold hybrid.GENERATOR sec1.AffinePoint.GENERATOR point.GX point.GY
  step with fromConstB _ (by rw [val_GX]; decide) as ⟨x, hx⟩
  step with fromConstB _ (by rw [val_GY]; decide) as ⟨y, hy⟩
  rw [val_GX] at hx
  rw [val_GY] at hy
  exact to_uncompressed_spec _ _ _ hx hy

/-- The generator's encoding decodes to the base point. -/
theorem elementPoint_g : elementPoint P384.nominalGroup.g = some P384.curve.g := by
  decide +kernel

theorem is_generator_loop_spec (g : Array Std.U8 97#usize) (hg : hybrid.GENERATOR = ok g)
    (element : Slice Std.U8) (hl : element.length = 97) (n : Std.Usize) (hn : n.val = 97) :
    hybrid.is_generator_loop n element 0#usize ⦃ b => b = true ↔ element.val = g.val ⦄ := by
  unfold hybrid.is_generator_loop
  have hgl : g.val.length = 97 := by simp
  have hel : element.val.length = 97 := hl
  apply loop.spec_decr_nat (fun i : Std.Usize => 97 - i.val)
    (fun i => i.val ≤ 97 ∧ ∀ j < i.val, element.val[j]? = g.val[j]?)
  · rintro i ⟨hi, hj⟩
    unfold hybrid.is_generator_loop.body
    split
    · have hi' : i.val < 97 := by scalar_tac
      step as ⟨a, ha⟩
      rw [hg, bind_ok]
      step as ⟨c, hc⟩
      have ea : element.val[i.val]? = some a := by
        rw [List.getElem?_eq_getElem (by omega), ha]
      have ec : g.val[i.val]? = some c := by
        rw [List.getElem?_eq_getElem (by omega), hc]
      split
      · rename_i hne
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro h
        rw [h, ec] at ea
        simp at hne
        exact hne (congrArg _ (Option.some.inj ea).symm)
      · rename_i hne
        have hac : a = c := UScalar.eq_of_val_eq (by simpa using hne)
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun j hj' => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by omega) with h | rfl
        · exact hj j h
        · rw [ea, ec, hac]
    · have hi' : i.val = 97 := by scalar_tac
      rw [WP.spec_ok]
      simp only [true_iff]
      apply List.ext_getElem?
      intro j
      by_cases h : j < 97
      · exact hj j (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- `is_generator` holds of the generator's encoding alone. -/
theorem is_generator_spec (element : Slice Std.U8) :
    hybrid.is_generator element ⦃ b =>
      b = true ↔ _root_.ecc_field.toBytes element = P384.nominalGroup.g ⦄ := by
  obtain ⟨g, hg, hgv⟩ := eq_ok_of_spec generator_spec
  have hgl : P384.nominalGroup.g.length = 97 := by rw [← hgv, octs_length]; rfl
  unfold hybrid.is_generator
  step with nelem_spec as ⟨n, hn⟩
  split
  · rename_i h
    rw [WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    intro h'
    apply (nelem_ne element n hn).mp h
    rw [← hgl, ← h']
    simp [_root_.ecc_field.toBytes]
  · rename_i h
    have h97 : element.length = 97 := not_not.mp (fun h' => h ((nelem_ne element n hn).mpr h'))
    apply spec_mono (is_generator_loop_spec g hg element h97 n hn)
    intro b hb
    rw [hb, ← hgv]
    exact (List.map_injective_iff.mpr ofNat_u8_injective).eq_iff.symm

/-! ## `Exp` -/

/-- The product that `exp` and `exp_batch` both compute from a decoded element. -/
def product (element : Slice Std.U8) (ap : sec1.AffinePoint)
    (scalar : ecc_field.element.Fe field.ScalarField 6#usize) : Result point.ProjectivePoint := do
  let b ← hybrid.is_generator element
  if b then mul.mul_base scalar
  else do
    let pp ← sec1.AffinePoint.projective ap
    mul.mul_variable pp scalar

theorem product_spec (element : Slice Std.U8) (ap : sec1.AffinePoint) (P : Point P384.curve.F)
    (hP : elementPoint (_root_.ecc_field.toBytes element) = some P) (hap : AffRepr ap P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a) :
    product element ap k ⦃ r => PointRepr r (P384.curve.smul a.val P) ⦄ := by
  unfold product
  step with is_generator_spec element as ⟨b, hb⟩
  split
  · rename_i h
    rw [hb.mp h, elementPoint_g] at hP
    cases hP
    exact mul_base_spec k a hk
  · cases P with
    | infinity => exact hap.elim
    | affine x y =>
      unfold sec1.AffinePoint.projective
      step with from_affine_spec hap.1 hap.2 as ⟨pp, hpp⟩
      exact mul_variable_spec pp _ hpp (elementPoint_onCurve hP) k a hk

/-- The result of encoding a point: `Identity` for `O`, and otherwise its uncompressed encoding. -/
def EncRes (r : core.result.Result (Array Std.U8 97#usize) Error) : Point P384.curve.F → Prop
  | .infinity => r = .Err ecc_p384.Error.Identity
  | .affine x y => ∃ o, r = .Ok o ∧ octs o = P384.curve.encodePoint false (.affine x y)

/-- `encode_finite` is the uncompressed encoding of a finite point, and `Identity` for `O`. -/
theorem encode_finite_spec {p : point.ProjectivePoint} {Q : Point P384.curve.F}
    (hp : PointRepr p Q) :
    hybrid.encode_finite p ⦃ r => EncRes r Q ⦄ := by
  unfold hybrid.encode_finite
  step with to_affine_spec hp as ⟨ax, ay, idm, hidm, hmatch⟩
  step with to_bool_spec' idm as ⟨b, hb⟩
  cases Q with
  | infinity => rw [ite_eq_left (by rw [hb]; simpa using hmatch), WP.spec_ok]; rfl
  | affine x y =>
    obtain ⟨h0, hax, hay⟩ := hmatch
    rw [ite_eq_right (by rw [hb]; simpa using h0)]
    unfold sec1.AffinePoint.from_coordinates_unchecked
    simp only [bind_ok]
    step with to_uncompressed_spec ⟨ax, ay⟩ x y hax hay as ⟨o, ho⟩
    exact ⟨o, rfl, ho⟩

/-- `exp` on an element that doesn't decode. -/
theorem exp_of_err {element : Slice Std.U8} {e : Error}
    (h : hybrid.decode_element element = ok (.Err e))
    (k : ecc_field.element.Fe field.ScalarField 6#usize) :
    hybrid.exp element k = ok (.Err e) := by
  unfold hybrid.exp
  rw [h]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  simp

/-- `exp` on a decoded element is the encoding of the product. -/
theorem exp_of_ok {element : Slice Std.U8} {ap : sec1.AffinePoint}
    (h : hybrid.decode_element element = ok (.Ok ap))
    (k : ecc_field.element.Fe field.ScalarField 6#usize) :
    hybrid.exp element k = (do let p ← product element ap k; hybrid.encode_finite p) := by
  obtain ⟨u, hu, -⟩ := eq_ok_of_spec guard_set_spec
  unfold hybrid.exp product
  rw [h]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hu]
  exact (bind_assoc_eq _ _ _).symm

/-- **`exp` is the nominal group's `Exp`**: for a scalar standing for `a`, the octets of `a P` for
the element's point `P`, and an error exactly where the group has one. -/
theorem exp_spec (element : Slice Std.U8)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a) :
    hybrid.exp element k ⦃ r =>
      match P384.nominalGroup.exp (_root_.ecc_field.toBytes element) a.val with
      | none => ∃ e, r = .Err e
      | some q => ∃ o, r = .Ok o ∧ octs o = q ⦄ := by
  obtain ⟨r, hr, hres⟩ := eq_ok_of_spec (decode_element_spec element)
  rw [group_exp_eq]
  cases hP : elementPoint (_root_.ecc_field.toBytes element) with
  | none =>
    rw [hP] at hres
    obtain ⟨e, rfl⟩ := hres
    rw [exp_of_err hr, WP.spec_ok]
    exact ⟨e, rfl⟩
  | some P =>
    rw [hP] at hres
    obtain ⟨ap, rfl, hap⟩ := hres
    rw [exp_of_ok hr]
    step with product_spec element ap P hP hap k a hk as ⟨p, hp⟩
    apply spec_mono (encode_finite_spec hp)
    intro r hr
    cases hS : P384.curve.smul a.val P with
    | infinity => rw [hS] at hr; exact ⟨_, hr⟩
    | affine x y => rw [hS] at hr; exact hr

/-- The group's `Exp` is defined on a valid element for a scalar in `[1, n − 1]`. -/
theorem group_exp_isSome {e : Bytes} {P : Point P384.curve.F} (hP : elementPoint e = some P)
    {x : Nat} (h0 : 0 < x) (hn : x < P384.n) :
    ∃ q, P384.nominalGroup.exp e x = some q ∧ q.length = 97 := by
  have hne := smul_ne_infinity (elementPoint_onCurve hP)
    (fun h => elementPoint_ne_infinity (h ▸ hP)) h0 hn
  rw [group_exp_eq, hP]
  cases hS : P384.curve.smul x P with
  | infinity => exact absurd hS hne
  | affine u v =>
    refine ⟨P384.curve.encodePoint false (.affine u v), by dsimp only; rw [hS], ?_⟩
    simp [Curve.encodePoint, Fp.toOctets, integerToOctets, byteLen_p]

/-- **`exp` succeeds** on a valid element with a scalar in `[1, n − 1]`, so an `expect` on its
result can't fire. -/
theorem exp_ok (element : Slice Std.U8) (P : Point P384.curve.F)
    (hP : elementPoint (_root_.ecc_field.toBytes element) = some P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a)
    (h0 : 0 < a.val) :
    hybrid.exp element k ⦃ r =>
      ∃ o, r = .Ok o ∧ P384.nominalGroup.exp (_root_.ecc_field.toBytes element) a.val =
        some (octs o) ⦄ := by
  obtain ⟨q, hq, -⟩ := group_exp_isSome hP h0 a.isLt
  apply spec_mono (exp_spec element k a hk)
  intro r hr
  rw [hq] at hr ⊢
  obtain ⟨o, rfl, ho⟩ := hr
  exact ⟨o, rfl, by rw [ho]⟩

/-! ## `ElementToSharedSecret` -/

theorem x_bytes_spec (ap : sec1.AffinePoint) (x : P384.curve.F) (hx : ReprB ap.x x) :
    sec1.AffinePoint.x_bytes ap ⦃ o => octs o = Fp.toOctets x ⦄ := by
  unfold sec1.AffinePoint.x_bytes
  step as ⟨s, back, hs, hback⟩
  step with write_be_bytesB ap.x x hx s (by rw [hs]; simp) as ⟨s1, hs1⟩
  have hlen : s1.val.length = 48 := by
    have := congrArg List.length hs1
    simpa [_root_.ecc_field.toBytes, integerToOctets] using this
  rw [hback, octs, Array.from_slice_val _ _ (by simpa using hlen)]
  show _root_.ecc_field.toBytes s1 = _
  rw [hs1, Fp.toOctets, byteLen_p]

/-- **`element_to_shared_secret` is the group's `ElementToSharedSecret`**: the x-coordinate's 48
octets, and an error exactly where the element is invalid. -/
theorem element_to_shared_secret_spec (element : Slice Std.U8) :
    hybrid.element_to_shared_secret element ⦃ r =>
      match P384.nominalGroup.elementToSharedSecret (_root_.ecc_field.toBytes element) with
      | none => ∃ e, r = .Err e
      | some z => ∃ o, r = .Ok o ∧ octs o = z ⦄ := by
  unfold hybrid.element_to_shared_secret
  step with decode_element_spec element as ⟨r, hr⟩
  rw [group_ess_eq]
  have hne := elementPoint_ne_infinity (e := _root_.ecc_field.toBytes element)
  rcases hP : elementPoint (_root_.ecc_field.toBytes element) with _ | (_ | ⟨x, y⟩)
  · rw [hP] at hr
    obtain ⟨e, rfl⟩ := hr
    simp only [core.result.Result.map, WP.spec_ok]
    exact ⟨e, rfl⟩
  · exact absurd hP hne
  · rw [hP] at hr
    obtain ⟨ap, rfl, hap⟩ := hr
    simp only [core.result.Result.map,
      hybrid.element_to_shared_secret.closure.Insts.CoreOpsFunctionFnOnceTupleAffinePointArrayU848.call_once]
    step with x_bytes_spec ap x hap.1 as ⟨o, ho⟩
    exact ⟨o, rfl, ho⟩

/-! ## Elements that `Exp` returns

The hybrid KEM feeds one `Exp` result to another and to `ElementToSharedSecret`, so it needs that
an encoded point decodes to itself. -/

theorem toOctets_length (x : P384.curve.F) : (Fp.toOctets x).length = 48 := by
  rw [Fp.toOctets, byteLen_p]; simp [integerToOctets]

theorem octetsToInteger_toOctets (x : P384.curve.F) : octetsToInteger (Fp.toOctets x) = x.val := by
  have hx : x.val < P384.p := x.isLt
  rw [Fp.toOctets, byteLen_p]
  exact _root_.ecc_field.octetsToInteger_integerToOctets 48 x.val (lt_trans hx (by decide +kernel))

/-- A point's encoding decodes to the point. -/
theorem elementPoint_encode {x y : P384.curve.F} (h : OnC (.affine x y)) :
    elementPoint (P384.curve.encodePoint false (.affine x y)) = some (.affine x y) := by
  have hl : (Fp.toOctets x ++ Fp.toOctets y).length = 96 := by
    rw [List.length_append, toOctets_length, toOctets_length]
  have he : P384.curve.encodePoint false (.affine x y) =
      0x04 :: (Fp.toOctets x ++ Fp.toOctets y) := rfl
  rw [he, elementPoint, ite_eq_left (by rw [List.length_cons, hl]), decode_uncompressed _ _ hl,
    ite_eq_right (by simp), List.take_left' (toOctets_length x), List.drop_left' (toOctets_length x),
    octetsToInteger_toOctets, octetsToInteger_toOctets]
  unfold Curve.partialPublicKeyValidation
  dsimp only
  rw [dite_eq_left x.isLt, dite_eq_left y.isLt]
  exact ite_eq_left h

/-- What `Exp` returns is a valid element, and its shared secret is its octets 1 to 48. -/
theorem group_exp_element {e q : Bytes} {x : Nat} (h : P384.nominalGroup.exp e x = some q) :
    (∃ Q, elementPoint q = some Q) ∧ q.length = 97 ∧
      P384.nominalGroup.elementToSharedSecret q = some ((q.drop 1).take 48) := by
  rw [group_exp_eq] at h
  cases hP : elementPoint e with
  | none => rw [hP] at h; cases h
  | some P =>
    rw [hP] at h
    dsimp only at h
    have hon := onC_smul (elementPoint_onCurve hP) x
    cases hS : P384.curve.smul x P with
    | infinity => rw [hS] at h; cases h
    | affine u v =>
      rw [hS] at h hon
      obtain rfl := Option.some.inj h
      have hel := elementPoint_encode hon
      refine ⟨⟨_, hel⟩, ?_, ?_⟩
      · simp [Curve.encodePoint, toOctets_length]
      · rw [group_ess_eq, hel]
        simp [Curve.encodePoint, List.take_left' (toOctets_length u)]

end ecc_p384
