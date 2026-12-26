/-
Ed25519 signing in `src/lib.rs` against the specification's `Ed25519.sign`: `sign_unchecked`
and `sign_unhardened` compute RFC 8032 §5.1.6's signature for the key `from_seed` derives.
-/
import Ed25519.Proofs.Ed25519Verify

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec

/-- The signing key `from_seed` derives from the 32-octet private key `sk`. -/
def KeyOf (key : ed25519.SigningKey) (sk : Bytes) : Prop :=
  octets key.public =
      Ed25519.encodePoint (Ed25519.curve.smul (Ed25519.secretScalar (sha512L sk)) Ed25519.curve.g) ∧
    octets key.prefix = (sha512L sk).drop 32 ∧
    scalar.SRepr key.scalar (Ed25519.secretScalar (sha512L sk) % Ed25519.L) ∧
    PtRepr key.point (toPt (Ed25519.curve.smul (Ed25519.secretScalar (sha512L sk)) Ed25519.curve.g))

theorem from_seed_key (seed : Array Std.U8 32#usize) :
    ed25519.SigningKey.from_seed seed ⦃ key => KeyOf key (octets seed) ⦄ :=
  from_seed_spec seed

theorem hash_to_scalar_spec (first second message : Slice Std.U8)
    (hb : first.length + second.length + message.length < 2 ^ 64) :
    ed25519.hash_to_scalar first second message ⦃ s =>
      scalar.SRepr s (Ed25519.leInteger (sha512L (sOctets first ++ sOctets second ++ sOctets message)) %
        Ed25519.L) ⦄ := by
  unfold ed25519.hash_to_scalar
  step with hash_spec first second message hb as ⟨d, hd⟩
  step with scalar.from_wide_bytes_spec d as ⟨s, hs⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl d
  rw [← leInteger_octets', hd] at hs
  exact hs

theorem octets_leOctets (out : Array Std.U8 32#usize) :
    octets out = Ed25519.leOctets (leNat out) 32 := by
  unfold Ed25519.leOctets
  apply List.ext_getElem
  · simp [octets]
  · intro i h1 h2
    simp only [octets, List.getElem_map, List.getElem_range]
    have hi : i < out.val.length := by simpa [octets] using h1
    rw [w8_eq_ofNat, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [pow_mul]; norm_num,
      leNat_eq, leL_byte _ _ hi, getElem!_pos out.val i hi]

theorem fp_ext {q : Nat} {a b : Fp q} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

theorem SRepr_add {x y : _root_.ecc_field.element.Fe scalar.Order 4#usize} {a b : Nat}
    (hx : scalar.SRepr x a) (hy : scalar.SRepr y b) :
    ecc_field.element.Fe.add ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x y ⦃ z =>
      scalar.SRepr z (a + b) ⦄ := by
  unfold ecc_field.element.Fe.add
  apply WP.spec_mono (_root_.ecc_field.fe_add_spec scalar.orderInst scalar.orderM
    scalar.orderM_spec.1 scalar.orderM_spec.2.2 x y _ _ hx hy)
  intro z hz
  unfold scalar.SRepr
  convert hz using 1
  apply fp_ext
  simp [Fp.ofNat, _root_.ecc_field.fp_add_val, Nat.add_mod]

theorem SRepr_mul {x y : _root_.ecc_field.element.Fe scalar.Order 4#usize} {a b : Nat}
    (hx : scalar.SRepr x a) (hy : scalar.SRepr y b) :
    ecc_field.element.Fe.mul ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x y ⦃ z =>
      scalar.SRepr z (a * b) ⦄ := by
  unfold ecc_field.element.Fe.mul
  apply WP.spec_mono (_root_.ecc_field.fe_mul_spec scalar.orderInst scalar.orderM
    scalar.orderM_spec.1 scalar.orderM_spec.2.2 x y _ _ hx hy)
  intro z hz
  unfold scalar.SRepr
  convert hz using 1
  apply fp_ext
  simp [Fp.ofNat, _root_.ecc_field.fp_mul_val, Nat.mul_mod]

theorem fe_wipe_spec (x : _root_.ecc_field.element.Fe scalar.Order 4#usize) :
    ecc_field.wipe.Fe.wipe ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x ⦃ _ => True ⦄ := by
  simp [ecc_field.wipe.Fe.wipe, _root_.ecc_field.zero_eq, WP.spec_ok]

theorem fe_zero_spec :
    ecc_field.element.Fe.ZERO ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 ⦃ _ => True ⦄ := by
  simp [ecc_field.element.Fe.ZERO, _root_.ecc_field.zero_eq, WP.spec_ok]

theorem sOctets_empty : sOctets (Std.Array.empty Std.U8).to_slice = [] := by
  simp [sOctets, Std.Array.empty, Array.to_slice]

/-- `sign_unchecked`: RFC 8032 §5.1.6's signature, and the nonce `r mod L` it returns. -/
theorem sign_unchecked_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64)
    (r0 : _root_.ecc_field.element.Fe scalar.Order 4#usize) :
    ed25519.SigningKey.sign_unchecked key message r0 ⦃ res =>
      octets res.1 = Ed25519.sign sha512L sk (sOctets message) ∧
      scalar.SRepr res.2
        (Ed25519.leInteger (sha512L ((sha512L sk).drop 32 ++ sOctets message)) % Ed25519.L) ⦄ := by
  obtain ⟨hpub, hpre, hsc, hpt⟩ := hk
  unfold ed25519.SigningKey.sign_unchecked
  simp only [lift, bind_ok, SB]
  have hb1 : (Array.to_slice key.prefix).length + (Array.to_slice (Std.Array.empty Std.U8)).length +
      message.length < 2 ^ 64 := by
    simp only [Slice.length, Array.to_slice, Std.Array.empty] at hm ⊢; simp; omega
  step with hash_to_scalar_spec _ _ message hb1 as ⟨r1, hr1⟩
  rw [sOctets_to_slice, sOctets_empty, List.append_nil, hpre] at hr1
  step with scalar.to_bytes_spec r1 _ hr1 as ⟨rb, hrb⟩
  step with mul_base_spec rb as ⟨ep, hep⟩
  step with compress_encode hep.proj as ⟨R, hR⟩
  have hb2 : (Array.to_slice R).length + (Array.to_slice key.public).length +
      message.length < 2 ^ 64 := by
    simp only [Slice.length, Array.to_slice] at hm ⊢; simp; omega
  step with hash_to_scalar_spec _ _ message hb2 as ⟨k, hkk⟩
  rw [sOctets_to_slice, sOctets_to_slice] at hkk
  step with SRepr_mul hkk hsc as ⟨ka, hka⟩
  step with SRepr_add hr1 hka as ⟨s4, hs4⟩
  step with fe_wipe_spec
  step with fe_wipe_spec
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl rb
  step as ⟨s5, back, hs5v, hs5l, hb⟩
  step as ⟨s7, hs7⟩
  step as ⟨s8, back1, hs8v, hs8l, hb1⟩
  step with scalar.to_bytes_spec s4 _ hs4 as ⟨a, ha⟩
  step as ⟨s10, hs10⟩
  refine ⟨?_, hr1⟩
  have hRl : R.val.length = 32 := R.property
  have hal : a.val.length = 32 := a.property
  have hv : (back1 s10).val = R.val ++ a.val := by
    rw [hb1, hs10, hb, hs7]
    simp [List.setSlice!, Array.to_slice, hRl, hal, List.take_of_length_le]
  have ho : octets (back1 s10) = octets R ++ octets a := by
    simp only [octets, hv, List.map_append]
  rw [hrb, Nat.mod_mod] at hR
  rw [ho, octets_leOctets a, ha]
  unfold Ed25519.sign
  simp only [Ed25519.octets]
  rw [← hR, ← hpub]
  generalize Ed25519.leInteger (sha512L (List.drop 32 (sha512L sk) ++ sOctets message)) = r
  generalize Ed25519.leInteger (sha512L (octets R ++ octets key.public ++ sOctets message)) = k
  generalize Ed25519.secretScalar (sha512L sk) = x
  have e : (r % Ed25519.L + k % Ed25519.L * (x % Ed25519.L)) % Ed25519.L = (r + k * x) % Ed25519.L := by
    rw [Nat.add_mod r, Nat.mul_mod k, Nat.add_mod (r % Ed25519.L), Nat.mod_mod]
  rw [e]

/-- `sign_unhardened` is RFC 8032 §5.1.6's signature. -/
theorem sign_unhardened_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.SigningKey.sign_unhardened key message ⦃ out =>
      octets out = Ed25519.sign sha512L sk (sOctets message) ⦄ := by
  unfold ed25519.SigningKey.sign_unhardened
  step with guard_set_spec
  step with fe_zero_spec as ⟨r0⟩
  step with sign_unchecked_spec key sk hk message hm r0 as ⟨out, r1, hout, _⟩
  step with fe_wipe_spec
  exact hout

/-- `verifies`, the check `sign` runs on its own signature, returns normally. -/
theorem verifies_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) (sig : Array Std.U8 64#usize) :
    ed25519.SigningKey.verifies key message sig ⦃ _ => True ⦄ := by
  have hpt := hk.2.2.2
  unfold ed25519.SigningKey.verifies
  simp only [lift, bind_ok, Array.to_slice_mut, FB]
  have hlen : sig.val.length = 64 := sig.property
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2⟩
  step as ⟨s4, hs4v, hs4l⟩
  step as ⟨s5, hs5⟩
  step with decompress_strict_spec as ⟨o, hon, hos⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i _ R
    have hRQ : ∃ Q, PtRepr R (toPt Q) := by
      cases hd : Ed25519.decodePoint? (octets ((Array.repeat 32#usize 0#u8).from_slice s2)) with
      | none => cases hon hd
      | some Q =>
        obtain ⟨q, hq, hpq⟩ := hos Q hd
        cases hq
        exact ⟨Q, hpq⟩
    obtain ⟨Q, hRp⟩ := hRQ
    step with scalar.from_canonical_bytes_spec as ⟨sc, can, hc, _⟩
    have hb : (Array.to_slice ((Array.repeat 32#usize 0#u8).from_slice s2)).length +
        (Array.to_slice key.public).length + message.length < 2 ^ 64 := by
      simp only [Slice.length, Array.to_slice] at hm ⊢; simp; omega
    step with hash_to_encoding_spec _ _ message hb as ⟨k, _⟩
    step with mul_base_spec as ⟨left, hleft⟩
    step with mul_curve_spec hpt k as ⟨ep, hep⟩
    step with add_spec hRp hep as ⟨right, hright⟩
    step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
    step with pt_ct_eq_spec hleft.proj hright.proj as ⟨c, hcc⟩
    step with ch_and_spec hc hcc as ⟨c1, hc1⟩
    step with ch_to_bool_spec hc1 as ⟨b, _⟩

theorem SRepr_ct_eq {x y : _root_.ecc_field.element.Fe scalar.Order 4#usize} {a b : Nat}
    (hx : scalar.SRepr x a) (hy : scalar.SRepr y b) :
    ecc_field.element.Fe.ct_eq ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4 x y ⦃ c =>
      ∃ P : Prop, Ch c P ⦄ := by
  unfold ecc_field.element.Fe.ct_eq
  apply WP.spec_mono (_root_.ecc_field.fe_ct_eq_spec scalar.orderInst scalar.orderM
    scalar.orderM_spec.2.2 x y _ _ hx hy)
  intro c hc
  exact ⟨_, hc⟩

/-- `sign` returns RFC 8032 §5.1.6's signature or reports `FaultDetected`; it never returns
another signature. -/
theorem sign_hardened_spec (key : ed25519.SigningKey) (sk : Bytes) (hk : KeyOf key sk)
    (message : Slice Std.U8) (hm : message.length + 64 < 2 ^ 64) :
    ed25519.SigningKey.sign key message ⦃ r =>
      (∀ out, r = .Ok out → octets out = Ed25519.sign sha512L sk (sOctets message)) ∧
      (∀ e, r = .Err e → e = Error.FaultDetected) ⦄ := by
  unfold ed25519.SigningKey.sign
  step with guard_set_spec
  step with fe_zero_spec as ⟨r0⟩
  step with sign_unchecked_spec key sk hk message hm r0 as ⟨out, r1, hout, hr1⟩
  simp only [lift, bind_ok]
  have hb1 : (Array.to_slice key.prefix).length + (Array.to_slice (Std.Array.empty Std.U8)).length +
      message.length < 2 ^ 64 := by
    simp only [Slice.length, Array.to_slice, Std.Array.empty] at hm ⊢; simp; omega
  step with hash_to_scalar_spec _ _ message hb1 as ⟨again, hag⟩
  step with SRepr_ct_eq hag hr1 as ⟨c, P, hc⟩
  step with ch_to_bool_spec hc as ⟨same, _⟩
  step with fe_wipe_spec
  step with fe_wipe_spec
  split
  · step with verifies_spec key sk hk message hm out as ⟨b⟩
    split
    · rw [WP.spec_ok]
      refine ⟨fun o ho => ?_, fun e he => (by cases he)⟩
      cases ho
      exact hout
    · step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl out
      exact ⟨fun o ho => (by cases ho), fun e he => (by cases he; rfl)⟩
  · step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl out
    exact ⟨fun o ho => (by cases ho), fun e he => (by cases he; rfl)⟩

end ed25519
