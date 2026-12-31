/-
`src/unclamped.rs`'s public functions against RFC 7748 §5's ladder (`Ecc.Spec.Montgomery`) with
the scalar taken as it is, not clamped: `x25519_integer` runs the ladder over all 256 bits of
its 32 octets, `x25519_unclamped` over the 253 bits of a scalar's residue in `[0, L)`, and
`x25519_base_unclamped` is `[k mod L]G` by the fixed-base comb. `cofactor_integer` is `8 (k mod L)`,
and `ClampedChain` keeps `x / 8 · b₀ · b₁ ⋯ mod L` for the clamped private key `x` and blinding
factors `bᵢ`, and multiplies by 8 times it.
-/
import X25519.Proofs.UnclampedCode
import X25519.Proofs.X25519Group

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery

/-! ## `multiply` -/

theorem u_ladder_value (B K U : Nat) :
    (uLadder B K (U : F)).1 * (uLadder B K (U : F)).2⁻¹ =
      zOf (p := Ecc.Spec.X25519.p) (Montgomery.ladder Ecc.Spec.X25519.a24 B K (Fp.ofNat U)) := by
  rw [← pow_p_sub_two, zOf_ladder, zOf_ofNat, a24_value]
  rfl

/-- `multiply` returns the octets of RFC 7748 §5's ladder over `N − 1` bits of `k`, from the
u-coordinate `u` decodes to. -/
theorem u_multiply_spec {N : Std.Usize} (hN : N.val = 254 ∨ N.val = 257)
    (k u : Array Std.U8 32#usize) :
    unclamped.multiply N k u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 (N.val - 1) (leNat k)
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ := by
  unfold unclamped.multiply
  step with guard_set_spec
  step with fe_from_bytes_spec u as ⟨x1, hb, hr⟩
  have hx1 : Elem x1 ((leNat u % 2 ^ 255 : Nat) : F) := ⟨bounded_carried hb, hr⟩
  step with u_ladder_spec hN k hx1 as ⟨x2, z2, hx2, hz2⟩
  step with fe_invert hz2 as ⟨zi, hzi⟩
  step with fe_mul hx2 hzi as ⟨o, ho⟩
  step with fe_to_bytes_spec ho as ⟨out, hout⟩
  step with fe_wipe_spec x2
  step with fe_wipe_spec z2
  rw [decodeUCoordinate_eq]
  apply encodeUCoordinate_eq
  rw [hout, u_ladder_value]
  show ZMod.val ((_ : Nat) : ZMod Ecc.Spec.X25519.p) = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Fp.isLt _)]

/-! ## Byte shifts -/

theorem getD_set_u8 (l : List Std.U8) (i j : Nat) (v : Std.U8) (hi : i < l.length) :
    (l.set i v).getD j 0#u8 = if j = i then v else l.getD j 0#u8 := by
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
    rfl
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm h)]

theorem index_getD (bytes : Array Std.U8 32#usize) (i : Nat) (h : i < bytes.val.length) :
    bytes.val[i] = bytes.val.getD i 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem above_spec (bytes : Array Std.U8 32#usize) (i1 : Std.Usize) :
    (if i1 < 32#usize then Array.index_usize bytes i1 else ok 0#u8) ⦃ b =>
      b.val = (bytes.val.getD i1.val 0#u8).val ⦄ := by
  split
  · step as ⟨b, hb⟩
    rw [hb, index_getD]
  · rw [WP.spec_ok, List.getD_eq_default _ _ (by simp; scalar_tac)]

theorem below_spec (bytes : Array Std.U8 32#usize) (i : Std.Usize) (hi : i.val < 32) :
    (if i > 0#usize then do
        let i1 ← i - 1#usize
        Array.index_usize bytes i1
      else ok 0#u8) ⦃ b =>
      b.val = if i.val = 0 then 0 else (bytes.val.getD (i.val - 1) 0#u8).val ⦄ := by
  split
  · step as ⟨i1, hi1⟩
    step as ⟨b, hb⟩
    rw [if_neg (by scalar_tac), hb, index_getD, hi1]
  · rw [WP.spec_ok, if_pos (by scalar_tac)]
    rfl

theorem or_mul_pow (v x k : Nat) (hv : v < 2 ^ k) : v ||| x * 2 ^ k = v + x * 2 ^ k :=
  or_disjoint v x k hv

/-- Byte `j` of `shift_right`'s output. -/
def shrByte (bytes : Array Std.U8 32#usize) (j : Nat) : Nat :=
  (bytes.val.getD j 0#u8).val / 2 ^ 3 + (bytes.val.getD (j + 1) 0#u8).val % 2 ^ 3 * 2 ^ 5

/-- Byte `j` of `shift_left`'s output. -/
def shlByte (bytes : Array Std.U8 32#usize) (j : Nat) : Nat :=
  (if j = 0 then 0 else (bytes.val.getD (j - 1) 0#u8).val / 2 ^ 5) +
    (bytes.val.getD j 0#u8).val % 2 ^ 5 * 2 ^ 3

theorem shift_right_loop_spec (bytes out : Array Std.U8 32#usize) (i : Std.Usize)
    (hi : i.val ≤ 32) (h : ∀ j < i.val, (out.val.getD j 0#u8).val = shrByte bytes j) :
    unclamped.shift_right_loop bytes out i ⦃ r =>
      ∀ j < 32, (r.val.getD j 0#u8).val = shrByte bytes j ⦄ := by
  unfold unclamped.shift_right_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ j < x.2.val, (x.1.val.getD j 0#u8).val = shrByte bytes j)
  · rintro ⟨out, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold unclamped.shift_right_loop.body
    rw [field_bytes_eq, cofactor_shift_eq]
    split
    · step as ⟨i1, hi1⟩
      step with above_spec bytes i1 as ⟨above, habove⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      simp only [lift, bind_ok]
      step as ⟨a, ha⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ha]
      simp only [Array.set_val_eq]
      rw [getD_set_u8 _ _ _ _ (by simp; scalar_tac)]
      by_cases hji : j = i.val
      · rw [if_pos hji, hji]
        have e3 : i3.val = (bytes.val.getD i.val 0#u8).val / 2 ^ 3 := by
          rw [hi3, hi2, index_getD, Nat.shiftRight_eq_div_pow]
        have e5 : i5.val = above.val % 2 ^ 3 * 2 ^ 5 := by
          rw [hi5, hi4, Nat.shiftLeft_eq, U8.size_eq]
          norm_num
          omega
        have hlt : i3.val < 2 ^ 5 := by
          have := (bytes.val.getD i.val 0#u8).hBounds
          rw [e3]
          scalar_tac
        unfold shrByte
        rw [UScalar.val_or, e5, or_mul_pow _ _ _ hlt, e3, habove, hi1]
      · rw [if_neg hji]
        exact h j (by scalar_tac)
    · rw [WP.spec_ok]
      intro j hj
      exact h j (by scalar_tac)
  · exact ⟨hi, h⟩

theorem shl_byte_eq (M k : Nat) :
    8 * M / 2 ^ (8 * (k + 1)) % 256 =
      M / 2 ^ (8 * k) % 256 / 2 ^ 5 + M / 2 ^ (8 * (k + 1)) % 256 % 2 ^ 5 * 2 ^ 3 := by
  have hQ : 0 < 2 ^ (8 * k) := by positivity
  rw [show 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 by ring, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  have hM := Nat.div_add_mod M (2 ^ (8 * k))
  have hmod := Nat.mod_lt M hQ
  have hr : 8 * (M % 2 ^ (8 * k)) / 2 ^ (8 * k) < 8 := Nat.div_lt_of_lt_mul (by omega)
  have h8 : 8 * M / 2 ^ (8 * k) = 8 * (M % 2 ^ (8 * k)) / 2 ^ (8 * k) + 8 * (M / 2 ^ (8 * k)) := by
    conv_lhs => rw [← hM]
    rw [show 8 * (2 ^ (8 * k) * (M / 2 ^ (8 * k)) + M % 2 ^ (8 * k)) =
      8 * (M % 2 ^ (8 * k)) + 2 ^ (8 * k) * (8 * (M / 2 ^ (8 * k))) by ring,
      Nat.add_mul_div_left _ _ hQ]
  rw [h8]
  generalize 8 * (M % 2 ^ (8 * k)) / 2 ^ (8 * k) = r at hr ⊢
  generalize M / 2 ^ (8 * k) = C
  norm_num
  omega

theorem shr_byte_eq (M k : Nat) :
    M / 8 / 2 ^ (8 * k) % 256 =
      M / 2 ^ (8 * k) % 256 / 2 ^ 3 + M / 2 ^ (8 * (k + 1)) % 256 % 2 ^ 3 * 2 ^ 5 := by
  rw [Nat.div_div_eq_div_mul, mul_comm 8, ← Nat.div_div_eq_div_mul,
    show 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 by ring, ← Nat.div_div_eq_div_mul]
  generalize M / 2 ^ (8 * k) = C
  norm_num
  omega

/-- `shift_right` divides the integer of its 32 octets by 8. -/
theorem shift_right_spec (bytes : Array Std.U8 32#usize) :
    unclamped.shift_right bytes ⦃ out => leNat out = leNat bytes / 8 ⦄ := by
  unfold unclamped.shift_right
  apply WP.spec_mono (shift_right_loop_spec bytes _ 0#usize (by simp) (fun j hj => by simp at hj))
  intro out h
  apply leNat_of_bytes out _ (lt_of_le_of_lt (Nat.div_le_self _ _) (leNat_lt32 bytes))
  intro j hj
  rw [h j hj]
  unfold shrByte
  rw [← leNat_byte bytes j, ← leNat_byte bytes (j + 1), shr_byte_eq]

theorem shift_left_loop_spec (bytes out : Array Std.U8 32#usize) (i : Std.Usize)
    (hi : i.val ≤ 32) (h : ∀ j < i.val, (out.val.getD j 0#u8).val = shlByte bytes j) :
    unclamped.shift_left_loop bytes out i ⦃ r =>
      ∀ j < 32, (r.val.getD j 0#u8).val = shlByte bytes j ⦄ := by
  unfold unclamped.shift_left_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ j < x.2.val, (x.1.val.getD j 0#u8).val = shlByte bytes j)
  · rintro ⟨out, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold unclamped.shift_left_loop.body
    rw [field_bytes_eq, cofactor_shift_eq]
    split
    · rename_i hlt
      step with below_spec bytes i (by scalar_tac) as ⟨below, hbelow⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      simp only [lift, bind_ok]
      step as ⟨a, ha⟩
      step as ⟨i6, hi6⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ha]
      simp only [Array.set_val_eq]
      rw [getD_set_u8 _ _ _ _ (by simp; scalar_tac)]
      by_cases hji : j = i.val
      · rw [if_pos hji, hji]
        have e2 : i2.val = (bytes.val.getD i.val 0#u8).val % 2 ^ 5 * 2 ^ 3 := by
          rw [hi2, hi1, index_getD, Nat.shiftLeft_eq, U8.size_eq]
          norm_num
          omega
        have e4 : i4.val = below.val / 2 ^ 5 := by
          rw [hi4, hi3, Nat.shiftRight_eq_div_pow]
        have hlt4 : i4.val < 2 ^ 3 := by
          have := below.hBounds
          rw [e4]
          scalar_tac
        unfold shlByte
        rw [UScalar.val_or, Nat.lor_comm, e2, or_mul_pow _ _ _ hlt4, e4, hbelow]
        by_cases h0 : i.val = 0
        · rw [if_pos h0, if_pos h0, Nat.zero_div]
        · rw [if_neg h0, if_neg h0]
      · rw [if_neg hji]
        exact h j (by scalar_tac)
    · rw [WP.spec_ok]
      intro j hj
      exact h j (by scalar_tac)
  · exact ⟨hi, h⟩

/-- `shift_left` multiplies the integer of its 32 octets by 8 when it is below `2^253`. -/
theorem shift_left_spec (bytes : Array Std.U8 32#usize) (hb : leNat bytes < 2 ^ 253) :
    unclamped.shift_left bytes ⦃ out => leNat out = 8 * leNat bytes ⦄ := by
  unfold unclamped.shift_left
  apply WP.spec_mono (shift_left_loop_spec bytes _ 0#usize (by simp) (fun j hj => by simp at hj))
  intro out h
  apply leNat_of_bytes out _ (by
    show 8 * leNat bytes < 2 ^ (8 * 32)
    omega)
  intro j hj
  rw [h j hj]
  unfold shlByte
  rcases j with _ | j
  · rw [if_pos rfl, ← leNat_byte bytes 0]
    norm_num
    omega
  · rw [if_neg (by omega), Nat.add_sub_cancel, ← leNat_byte bytes j, ← leNat_byte bytes (j + 1),
      shl_byte_eq]

/-! ## The public functions -/

theorem L_lt_253 : Ecc.Spec.Ed25519.L < 2 ^ 253 := by unfold Ecc.Spec.Ed25519.L; norm_num

theorem L_gt_252 : 2 ^ 252 < Ecc.Spec.Ed25519.L := by unfold Ecc.Spec.Ed25519.L; norm_num

theorem L_pos : 0 < Ecc.Spec.Ed25519.L := lt_trans (by positivity) L_gt_252

/-- The scalar's wipe returns zero. -/
theorem scalar_wipe_spec (x : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) :
    ecc_field.wipe.Fe.wipe ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x ⦃ r =>
      scalar.SRepr r 0 ⦄ := by
  unfold ecc_field.wipe.Fe.wipe
  rw [_root_.ecc_field.zero_eq, WP.spec_ok]
  exact _root_.ecc_field.zero_repr scalar.orderM

theorem fp_ofNat_mul_mod {q : Nat} [NeZero q] (a b : Nat) :
    (Fp.ofNat a : Fp q) * Fp.ofNat (b % q) = Fp.ofNat (a * b) := by
  show (Fp.ofNat ((a % q) * (b % q % q)) : Fp q) = Fp.ofNat (a * b)
  unfold Fp.ofNat
  simp only [Nat.mod_mod, ← Nat.mul_mod]

/-- **`x25519_integer`**: RFC 7748 §5's ladder over all 256 bits of `k`, taken as they are. -/
theorem x25519_integer_spec (k u : Array Std.U8 32#usize) :
    unclamped.x25519_integer k u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 256 (leNat k)
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ := by
  unfold unclamped.x25519_integer
  have h := u_multiply_spec (N := 257#usize) (Or.inr (by simp)) k u
  rwa [show (257#usize : Std.Usize).val - 1 = 256 by simp] at h

/-- **`x25519_unclamped`**: RFC 7748 §5's ladder over the 253 bits of the scalar's residue
`n mod L`. -/
theorem x25519_unclamped_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : scalar.SRepr k n) (u : Array Std.U8 32#usize) :
    unclamped.x25519_unclamped k u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 253 (n % Ecc.Spec.Ed25519.L)
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ := by
  unfold unclamped.x25519_unclamped
  step with guard_set_spec
  step with scalar.to_bytes_spec k n hk as ⟨bytes, hbytes⟩
  have h := u_multiply_spec (N := 254#usize) (Or.inl (by simp)) bytes u
  rw [show (254#usize : Std.Usize).val - 1 = 253 by simp, hbytes] at h
  step with h as ⟨out, hout⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl bytes
  exact hout

/-- **`x25519_base_unclamped`** is the u-coordinate of `[n mod L]G`, by the fixed-base comb. -/
theorem x25519_base_unclamped_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : scalar.SRepr k n) :
    unclamped.x25519_base_unclamped k ⦃ out => leNat out = (montU (toPt (Ed25519.curve.smul
      (n % Ecc.Spec.Ed25519.L) Ed25519.curve.g))).val ⦄ := by
  unfold unclamped.x25519_base_unclamped
  step with guard_set_spec
  step with scalar.to_bytes_spec k n hk as ⟨bytes, hbytes⟩
  step with mul_base_spec bytes as ⟨pt, hpt⟩
  step with to_montgomery_spec hpt.proj as ⟨out, hout⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl bytes
  step with pt_wipe_spec pt
  rw [← hbytes]
  exact hout

/-- **`cofactor_integer`** is the 32 octets of `8 (n mod L)`. -/
theorem cofactor_integer_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : scalar.SRepr k n) :
    unclamped.cofactor_integer k ⦃ out => leNat out = 8 * (n % Ecc.Spec.Ed25519.L) ⦄ := by
  unfold unclamped.cofactor_integer
  step with guard_set_spec
  step with scalar.to_bytes_spec k n hk as ⟨bytes, hbytes⟩
  step with shift_left_spec bytes (by rw [hbytes]; exact lt_trans (Nat.mod_lt _ L_pos) L_lt_253)
    as ⟨out, hout⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl bytes
  rw [hout, hbytes]

/-- **`ClampedChain::new`** keeps `x / 8`, `x` the clamped private key: below `2^252`, so the
canonical decoding always takes it. -/
theorem clamped_chain_new_spec (x : Array Std.U8 32#usize) :
    unclamped.ClampedChain.new x ⦃ c =>
      scalar.SRepr c (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8) ⦄ := by
  unfold unclamped.ClampedChain.new
  step with guard_set_spec
  step with clamp_spec x as ⟨kc, hdec, _⟩
  step with shift_right_spec kc as ⟨eighth, he⟩
  step with scalar.from_canonical_bytes_spec eighth as ⟨k, c, _, hk⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl kc
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl eighth
  have hd := decodeScalar25519_lt (octets x) (by simp [octets])
  have hlt : leNat eighth < Ecc.Spec.Ed25519.L := by
    rw [he, ← hdec]
    refine lt_trans (Nat.div_lt_of_lt_mul ?_) L_gt_252
    rw [show 8 * 2 ^ 252 = 2 ^ 255 by norm_num]
    exact hd
  rw [hdec, ← he]
  exact hk hlt

/-- The scalar field's `MODULUS`, through this crate's copy of `FieldParams`. -/
theorem scalar_modulus_eq :
    (ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 :
      ecc_field.element.FieldParams _root_.ecc_25519.scalar.Order 4#usize).toEccField.MODULUS =
      ok scalar.orderM := by
  have h := scalar.orderM_spec.1
  unfold scalar.orderInst _root_.ecc_25519.ecc_field.element.FieldParams.toEccField at h
  unfold ecc_field.element.FieldParams.toEccField
  exact h

/-- `Fe::mul` on scalars is multiplication modulo `L`. -/
theorem scalar_mul_spec (x y : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize)
    (a b : Nat) (hx : scalar.SRepr x a) (hy : scalar.SRepr y (b % Ecc.Spec.Ed25519.L)) :
    ecc_field.element.Fe.mul ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x y ⦃ z =>
      scalar.SRepr z (a * b) ⦄ := by
  unfold ecc_field.element.Fe.mul
  apply WP.spec_mono (_root_.ecc_field.fe_mul_spec _ scalar.orderM scalar_modulus_eq
    scalar.orderM_spec.2.2 x y _ _ hx hy)
  intro z hz
  rw [← scalar.val_orderM, fp_ofNat_mul_mod] at hz
  exact hz

/-- **`ClampedChain::blind`** multiplies the scalar it keeps by the clamped factor, modulo `L`. -/
theorem clamped_chain_blind_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : scalar.SRepr c m) (f : Array Std.U8 32#usize) :
    unclamped.ClampedChain.blind c f ⦃ r =>
      scalar.SRepr r (m * Ecc.Spec.X25519.decodeScalar25519 (octets f)) ⦄ := by
  unfold unclamped.ClampedChain.blind
  step with guard_set_spec
  step with clamp_spec f as ⟨fc, hdec, _⟩
  step with scalar.from_bytes_reduced_spec fc as ⟨b, hb⟩
  step with scalar_mul_spec c b m (leNat fc) hc hb as ⟨r, hr⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl fc
  step with scalar_wipe_spec b
  rw [hdec]
  exact hr

/-- **`ClampedChain::x25519`** is RFC 7748 §5's ladder over 256 bits of `8 (m mod L)`. -/
theorem clamped_chain_x25519_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : scalar.SRepr c m) (u : Array Std.U8 32#usize) :
    unclamped.ClampedChain.x25519 c u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 256 (8 * (m % Ecc.Spec.Ed25519.L))
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ := by
  unfold unclamped.ClampedChain.x25519
  step with guard_set_spec
  step with cofactor_integer_spec c m hc as ⟨integer, hi⟩
  step with x25519_integer_spec integer u as ⟨out, hout⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl integer
  rw [hout, hi]

/-- Dropping a `ClampedChain` leaves the scalar zero. -/
theorem clamped_chain_drop_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) :
    unclamped.ClampedChain.Insts.CoreOpsDropDrop.drop c ⦃ r => scalar.SRepr r 0 ⦄ := by
  unfold unclamped.ClampedChain.Insts.CoreOpsDropDrop.drop
  step with scalar_wipe_spec c as ⟨r, hr⟩
  exact hr

end x25519
