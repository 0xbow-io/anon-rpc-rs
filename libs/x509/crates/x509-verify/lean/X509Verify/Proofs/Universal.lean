import X509Verify.Proofs.Strings

/-!
# Universal primitive contents (X.690 §8)

`generic::decode_universal` of `src/generic.rs`, proven on the extracted code for every tag and
contents: it accepts exactly what `Der.decodeUniversal` decodes, refuses the rest with its error,
and its `Primitive` stands for the specification's `Value`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

/-- A Rust `Primitive` of a tag's contents `c` and the specification `Value` it stands for: the
checked contents carry the value the specification decodes from them. -/
def primRel (t : der.Tag) (c : Slice Std.U8) : generic.Primitive → Value → Prop
  | .Boolean b, .boolean b' => b = b'
  | .Integer s, .integer i => s = c ∧ decodeInteger (bytes c.val) = .ok i
  | .BitString bs, .bitString b => bitRel bs b
  | .OctetString s, .octetString b => s = c ∧ b = bytes c.val
  | .Null, .null => True
  | .Oid s, .oid arcs => s = c ∧ decodeOid (bytes c.val) = .ok arcs
  | .RelativeOid s, .relativeOid arcs => s = c ∧ decodeRelativeOid (bytes c.val) = .ok arcs
  | .UtcTime x, .utcTime y => dateTime x = y
  | .GeneralizedTime x, .generalizedTime y => dateTime x = y
  | .String n s, .string m cps => n.val = m ∧ s = c ∧ decodeString m (bytes c.val) = some (.ok cps)
  | .Other s, .primitive t' b => s = c ∧ tag t = t' ∧ b = bytes c.val
  | _, _ => False

@[simp] theorem except_map_ok {α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except X509.Spec.Der.Error α)) = .ok (f a) := rfl

@[simp] theorem except_map_error {α β : Type} (f : α → β) (e : X509.Spec.Der.Error) :
    (f <$> (Except.error e : Except X509.Spec.Der.Error α)) = .error e := rfl

/-- Rust's `?` on a checked result, then a `Primitive` built from it, against the specification's
`<$>`. -/
theorem try_map {α β : Type} {rel : α → β → Prop} (t : der.Tag) (c : Slice Std.U8)
    (r : core.result.Result α der.DerError) (s : Except X509.Spec.Der.Error β)
    (h : Agrees rel r s) (k : α → generic.Primitive) (k' : β → Value)
    (hk : ∀ a b, rel a b → primRel t c (k a) (k' b)) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue v => ok (core.result.Result.Ok (k v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          generic.Primitive (core.convert.FromSame der.DerError) residual) ⦃ x =>
      Agrees (primRel t c) x (k' <$> s) ⦄ := by
  cases r with
  | Ok a =>
    obtain ⟨b, hs, hab⟩ := agrees_ok_inv h
    subst hs
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, except_map_ok,
      agrees_ok_ok]
    exact hk a b hab
  | Err e =>
    rw [agrees_err_inv h]
    rust_try_err
    rfl

theorem tag_number (t : der.Tag) : (tag t).number = t.number.val := rfl

theorem decode_universal_spec (t : der.Tag) (c : Slice Std.U8) :
    generic.decode_universal t c ⦃ r =>
      Agrees (primRel t c) r (decodeUniversal (tag t) (bytes c.val)) ⦄ := by
  unfold generic.decode_universal
  split
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((1#32#uscalar : Std.U32)).val = 1 from rfl]
    step with decode_boolean_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((2#32#uscalar : Std.U32)).val = 2 from rfl]
    step with check_integer_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((3#32#uscalar : Std.U32)).val = 3 from rfl]
    step with decode_bit_string_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((4#32#uscalar : Std.U32)).val = 4 from rfl]
    simp only [WP.spec_ok, except_pure, agrees_ok_ok]
    exact ⟨rfl, rfl⟩
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((5#32#uscalar : Std.U32)).val = 5 from rfl]
    step with decode_null_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((6#32#uscalar : Std.U32)).val = 6 from rfl]
    step with check_oid_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((10#32#uscalar : Std.U32)).val = 10 from rfl]
    step with check_integer_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((13#32#uscalar : Std.U32)).val = 13 from rfl]
    step with check_relative_oid_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((23#32#uscalar : Std.U32)).val = 23 from rfl]
    step with decode_utc_time_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h
    rw [decodeUniversal, tag_number, h, show ((24#32#uscalar : Std.U32)).val = 24 from rfl]
    step with decode_generalized_time_spec c as ⟨r, hr⟩
    cases r with
    | Ok a =>
      obtain ⟨b, hs, hab⟩ := agrees_ok_inv hr
      rw [hs]
      rust_try_ok
      simp only [WP.spec_ok, except_map_ok, agrees_ok_ok]
      first | exact hab | exact ⟨rfl, hs⟩ | trivial | exact ⟨rfl, rfl, rfl⟩
    | Err e =>
      rw [agrees_err_inv hr]
      rust_try_err
      rfl
  · rename_i h1 h2 h3 h4 h5 h6 h10 h13 h23 h24
    have ne : ∀ k : Std.U32, (t.number = k → False) → t.number.val ≠ k.val := fun k h e =>
      h (UScalar.eq_of_val_eq e)
    have a1 : t.number.val ≠ 1 := ne _ h1
    have a2 : t.number.val ≠ 2 := ne _ h2
    have a3 : t.number.val ≠ 3 := ne _ h3
    have a4 : t.number.val ≠ 4 := ne _ h4
    have a5 : t.number.val ≠ 5 := ne _ h5
    have a6 : t.number.val ≠ 6 := ne _ h6
    have a10 : t.number.val ≠ 10 := ne _ h10
    have a13 : t.number.val ≠ 13 := ne _ h13
    have a23 : t.number.val ≠ 23 := ne _ h23
    have a24 : t.number.val ≠ 24 := ne _ h24
    have hspec : decodeUniversal (tag t) (bytes c.val) =
        match decodeString t.number.val (bytes c.val) with
        | some r => .string t.number.val <$> r
        | none => pure (.primitive (tag t) (bytes c.val)) := by
      rw [decodeUniversal, tag_number]
      split <;> first | (exfalso; omega) | rfl
    rw [hspec]
    step with check_string_spec t.number c as ⟨o, ho⟩
    cases hd : decodeString t.number.val (bytes c.val) with
    | none =>
      rw [hd] at ho
      cases o with
      | none => simp only [WP.spec_ok, except_pure, agrees_ok_ok]; exact ⟨rfl, rfl, rfl⟩
      | some _ => exact absurd ho id
    | some x =>
      rw [hd] at ho
      cases o with
      | none => exact absurd ho id
      | some res =>
        simp only [StrAgrees] at ho
        cases res with
        | Ok u =>
          obtain ⟨cps, hx, _⟩ := agrees_ok_inv ho
          subst hx
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok,
            except_map_ok, agrees_ok_ok]
          exact ⟨rfl, rfl, hd⟩
        | Err e =>
          rw [agrees_err_inv ho]
          rust_try_err
          rfl

theorem decodeString_isSome (n : Nat) (c : Bytes) :
    (decodeString n c).isSome = decide (n ∈ stringTypes) := by
  unfold decodeString
  split <;> simp_all [stringTypes]

/-- `primitive_only` is `Der.primitiveOnly`: the universal types whose encoding is always
primitive. -/
theorem primitive_only_spec (n : Std.U32) :
    generic.primitive_only n ⦃ r => r = primitiveOnly n.val ⦄ := by
  unfold generic.primitive_only
  have hps : primitiveOnly n.val = (decide (n.val ∈ [1, 2, 3, 4, 5, 6, 10, 13, 23, 24]) ||
      decide (n.val ∈ stringTypes)) := by
    rw [primitiveOnly, decodeString_isSome]; simp
  rw [hps]
  have tail : ∀ (b : Bool), b = decide (n.val ∈ [1, 2, 3, 4, 5, 6, 10, 13, 23, 24]) →
      (do
        let b ← ok b
        if b = true then ok true else der.is_string_type n) ⦃ r =>
        r = (decide (n.val ∈ [1, 2, 3, 4, 5, 6, 10, 13, 23, 24]) ||
          decide (n.val ∈ stringTypes)) ⦄ := by
    intro b hb
    simp only [bind_ok]
    split
    · rename_i h; simp only [WP.spec_ok]; rw [← hb, h]; rfl
    · rename_i h
      step with is_string_type_spec n as ⟨r, hr⟩
      rw [hr, ← hb]; simp at h; simp [h]
  have ne : ∀ k : Std.U32, (n = k → False) → n.val ≠ k.val := fun k h e =>
    h (UScalar.eq_of_val_eq e)
  repeat' split
  all_goals apply tail
  all_goals first
    | decide
    | (rw [eq_comm, decide_eq_true_iff]; simp only [List.mem_cons, List.not_mem_nil]; scalar_tac)
    | (rename_i h10 h13 h23 h24
       have := ne _ h10; have := ne _ h13; have := ne _ h23; have := ne _ h24
       rw [eq_comm, decide_eq_false_iff_not]; simp only [List.mem_cons, List.not_mem_nil]
       simp only [show (10#32#uscalar : Std.U32).val = 10 from rfl,
         show (13#32#uscalar : Std.U32).val = 13 from rfl,
         show (23#32#uscalar : Std.U32).val = 23 from rfl,
         show (24#32#uscalar : Std.U32).val = 24 from rfl] at *
       scalar_tac)

end X509Verify
