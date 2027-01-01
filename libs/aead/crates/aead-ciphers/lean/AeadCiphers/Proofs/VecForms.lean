import AeadCiphers.Funs
import AeadCiphers.Proofs.Ct

/-!
# The vector forms

The vector-returning `seal` and `open` of every AEAD, on every target, are the same code around
the AEAD's in-place function: `seal` copies the plaintext into a vector, seals it in place and
appends the tag through `vector::sealed_vec`, and `open` splits the tag off through
`vector::open_buffer` and opens the rest in place. The theorems here prove each shape once, for
any error type and any in-place function, and aes-gcm's and chacha20-poly1305's proofs apply them.
-/

open Aeneas Aeneas.Std Result
open aead_ciphers

namespace AeadCiphers.VecForms

theorem bind_congr {α β : Type} {m : Result α} {f g : α → Result β} (h : ∀ x, f x = g x) :
    Std.bind m f = Std.bind m g :=
  congrArg _ (funext h)

theorem of_bind_ok {α β : Type} {m : Result α} {f : α → Result β} {c : β}
    (h : (do let x ← m; f x) = ok c) : ∃ x, m = ok x ∧ f x = ok c := by
  cases m <;> simp_all

theorem exists_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m <;> simp_all

theorem extend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  apply WP.spec_bind (List.clone_spec (fun x _ => rfl))
  rintro l ⟨hl, _⟩
  simp only [WP.spec_ok, alloc.vec.Vec.from_val, hl]


/-- Every AEAD's vector `seal`: the plaintext copied into a vector, sealed in place by `f`, and
the tag appended by `sv`, or the vector wiped and the error returned. `P` holds of the ciphertext
and the tag `f` returns, and `Q` of its error. -/
theorem seal_vec_form {ε : Type} (pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max)
    (P : List Std.U8 → Array Std.U8 16#usize → Prop) (Q : ε → Prop)
    (f : Slice Std.U8 → Result (core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8))
    (hf : ∀ b : Slice Std.U8, b.val = pt.val → f b ⦃ r =>
      match r.1 with
      | .Ok t => r.2.length = pt.length ∧ P r.2.val t
      | .Err e => Q e ⦄)
    (sv : alloc.vec.Vec Std.U8 → core.result.Result (Array Std.U8 16#usize) ε →
      Result (core.result.Result (alloc.vec.Vec Std.U8) ε))
    (hok : ∀ v t, sv v (.Ok t) = (do
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t.to_slice
      ok (.Ok v1)))
    (herr : ∀ v e, sv v (.Err e) ⦃ r => r = .Err e ⦄) :
    (do
      let out ← aead_ciphers.vector.seal_buffer pt
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let (sealed, s1) ← f s
      let out1 := deref_mut_back s1
      sv out1 sealed) ⦃ r =>
      match r with
      | .Ok v => ∃ c t, v.val = c ++ t.val ∧ P c t
      | .Err e => Q e ⦄ := by
  unfold aead_ciphers.vector.seal_buffer
  have hT : _root_.aead_ciphers.TAG_BYTES = 16#usize := by simp [_root_.aead_ciphers.TAG_BYTES]
  simp only [hT, alloc.vec.Vec.with_capacity]
  step as ⟨n, hn⟩
  step with extend_spec (alloc.vec.Vec.new Std.U8) pt (by simp) as ⟨out, hout⟩
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
  have hv : out.slice.val = pt.val := by
    have : out.val = pt.val := by simpa [alloc.vec.Vec.new] using hout
    exact this
  apply WP.spec_bind (hf out.slice hv)
  rintro ⟨sealed, s1⟩ hr
  cases sealed with
  | Err e =>
    apply WP.spec_mono (herr _ e)
    rintro r rfl
    exact hr
  | Ok t =>
    obtain ⟨hl, hP⟩ := hr
    simp only at hl hP
    show sv _ (.Ok t) ⦃ _ ⦄
    rw [hok]
    step with extend_spec ⟨s1⟩ t.to_slice
      (by
        have h1 : (alloc.vec.Vec.mk s1).val.length = pt.val.length := hl
        have h2 : (alloc.vec.Vec.mk s1).length = (alloc.vec.Vec.mk s1).val.length := rfl
        have h3 : pt.length = pt.val.length := rfl
        simp only [Slice.length, Array.to_slice] at *
        simp; omega) as ⟨v, hv'⟩
    exact ⟨s1.val, t, by rw [hv', Array.val_to_slice]; rfl, hP⟩

/-- The last 16 octets of a sealed input, its tag. -/
def lastTag (sealed : Slice Std.U8) (h : 16 ≤ sealed.length) : Array Std.U8 16#usize :=
  Array.make 16#usize (sealed.val.drop (sealed.length - 16))
    (by rw [List.length_drop]; simp only [Slice.length] at h ⊢; simp; omega)

/-- The code of the vector `open`, for the `open_in_place_detached` `f`. -/
def openVecForm {ε : Type} (unauthentic : ε) (sealed : Slice Std.U8)
    (f : Slice Std.U8 → Array Std.U8 16#usize →
      Result (core.result.Result Unit ε × Slice Std.U8)) :
    Result (core.result.Result (alloc.vec.Vec Std.U8) ε) := do
  let o ← aead_ciphers.vector.open_buffer sealed
  match o with
  | none => ok (core.result.Result.Err unauthentic)
  | some p =>
    let (out, tag) := p
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (r, s1) ← f s tag
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let out1 := deref_mut_back s1
      ok (core.result.Result.Ok out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame ε) residual

/-- Every AEAD's vector `open`: the last 16 octets split off as the tag, and the rest copied into
a vector and opened in place by `f`. `P` holds of the ciphertext, the tag and the plaintext `f`
returns, and `Q` of the ciphertext, the tag and its error. `f` need meet them only on a ciphertext
16 octets shorter than the input, or shorter still. -/
theorem open_vec_form_within {ε : Type} (unauthentic : ε) (sealed : Slice Std.U8)
    (P : List Std.U8 → Array Std.U8 16#usize → List Std.U8 → Prop)
    (Q : List Std.U8 → Array Std.U8 16#usize → ε → Prop)
    (f : Slice Std.U8 → Array Std.U8 16#usize → Result (core.result.Result Unit ε × Slice Std.U8))
    (hf : ∀ b tag, b.length + 16 ≤ sealed.length → f b tag ⦃ r =>
      match r.1 with
      | .Ok _ => P b.val tag r.2.val
      | .Err e => Q b.val tag e ⦄) :
    openVecForm unauthentic sealed f ⦃ r =>
      if h : 16 ≤ sealed.length then
        match r with
        | .Ok v => P (sealed.val.take (sealed.length - 16)) (lastTag sealed h) v.val
        | .Err e => Q (sealed.val.take (sealed.length - 16)) (lastTag sealed h) e
      else r = .Err unauthentic ⦄ := by
  unfold openVecForm aead_ciphers.vector.open_buffer
  have hT : _root_.aead_ciphers.TAG_BYTES = 16#usize := by simp [_root_.aead_ciphers.TAG_BYTES]
  simp only [hT, lift, bind_ok]
  have hcs := Usize.checked_sub_bv_spec (Slice.len sealed) 16#usize
  have hl : (Slice.len sealed).val = sealed.length := by simp
  have h16 : (16#usize).val = 16 := rfl
  revert hcs
  generalize (Slice.len sealed).checked_sub 16#usize = o
  intro hcs
  cases o with
  | none =>
    simp only [hl, h16] at hcs
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok,
      dif_neg (show ¬ 16 ≤ sealed.length by omega)]
  | some split =>
    obtain ⟨hle, hsv, -⟩ := hcs
    simp only [hl, h16] at hle hsv
    have hle' : 16 ≤ sealed.val.length := hle
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, Array.to_slice_mut]
    step with core.slice.Slice.split_at.spec sealed split (by scalar_tac) as
      ⟨p, hctl, htgl, hct, htg⟩
    obtain ⟨ct, tg⟩ := p
    simp only at hctl htgl hct htg ⊢
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
      (Array.repeat 16#usize 0#u8).to_slice tg (by simp [htgl, hsv]; omega) as ⟨s2, hs2⟩
    subst hs2
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 ct (fun x _ => rfl) as ⟨v, hv⟩
    simp only [alloc.vec.Vec.deref_mut]
    have hexp : (Array.repeat 16#usize 0#u8).from_slice s2 = lastTag sealed hle := by
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by simp [htgl, hsv]; omega), lastTag, Array.make_val, htg, hsv]
    rw [hexp]
    have hvl : v.slice.length + 16 ≤ sealed.length := by
      have : v.slice.val = sealed.val.take (sealed.length - 16) := by rw [← hsv, ← hct, ← hv]
      have h1 : v.slice.length = v.slice.val.length := rfl
      have h2 : sealed.length = sealed.val.length := rfl
      rw [h1, this, List.length_take, ← h2]; omega
    apply WP.spec_bind (hf v.slice (lastTag sealed hle) hvl)
    rintro ⟨r1, s1⟩ hr
    have hvs : v.slice.val = sealed.val.take (sealed.length - 16) := by
      rw [← hsv, ← hct, ← hv]
    rw [hvs] at hr
    simp only [dif_pos hle]
    cases r1 with
    | Ok u =>
      show (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch
          (.Ok u : core.result.Result Unit ε)
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (alloc.vec.Vec.mk s1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame ε) residual) ⦃ _ ⦄
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok]
      exact hr
    | Err e =>
      show (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch
          (.Err e : core.result.Result Unit ε)
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (alloc.vec.Vec.mk s1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame ε) residual) ⦃ _ ⦄
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rw [bind_tc_ok, WP.spec_ok]
      exact hr

/-- `open_vec_form_within` for an `f` that meets `P` and `Q` on every ciphertext. -/
theorem open_vec_form {ε : Type} (unauthentic : ε) (sealed : Slice Std.U8)
    (P : List Std.U8 → Array Std.U8 16#usize → List Std.U8 → Prop)
    (Q : List Std.U8 → Array Std.U8 16#usize → ε → Prop)
    (f : Slice Std.U8 → Array Std.U8 16#usize → Result (core.result.Result Unit ε × Slice Std.U8))
    (hf : ∀ b tag, f b tag ⦃ r =>
      match r.1 with
      | .Ok _ => P b.val tag r.2.val
      | .Err e => Q b.val tag e ⦄) :
    openVecForm unauthentic sealed f ⦃ r =>
      if h : 16 ≤ sealed.length then
        match r with
        | .Ok v => P (sealed.val.take (sealed.length - 16)) (lastTag sealed h) v.val
        | .Err e => Q (sealed.val.take (sealed.length - 16)) (lastTag sealed h) e
      else r = .Err unauthentic ⦄ :=
  open_vec_form_within unauthentic sealed P Q f (fun b tag _ => hf b tag)

end AeadCiphers.VecForms
