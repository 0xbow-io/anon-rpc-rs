import X509Verify.Proofs.Message

/-!
# The `MTCProof` encoding (draft-ietf-plants-merkle-tree-certs-09 §6.2)

`Tls` is a cursor; the specification consumes octets. A list of items stays as its octets, and
`items` is what the specification reads from them.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

@[simp] theorem branch_some {T : Type} (a : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some a) = ok (.Continue a) := rfl
@[simp] theorem branch_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := rfl
@[simp] theorem residual_none (T : Type) (o : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T o = ok none := by
  cases o <;> rfl

/-- The cursor is within its input. -/
def TlsOk (t : mtc.Tls) : Prop := t.pos.val ≤ t.input.length

/-- The octets the cursor has left. -/
def tls (t : mtc.Tls) : Bytes := suffix t.input t.pos.val

theorem tls_length {t : mtc.Tls} : (tls t).length = t.input.length - t.pos.val := suffix_length _ _

/-- A read from `t` that returns the specification's value and leaves its rest. -/
def ReadsTls {α β : Type} (t : mtc.Tls) (rel : α → β → Prop) (x : Option α × mtc.Tls)
    (y : Option (β × Bytes)) : Prop :=
  match x.1, y with
  | none, none => True
  | some a, some (b, rest) =>
    rel a b ∧ TlsOk x.2 ∧ tls x.2 = rest ∧ x.2.input = t.input ∧ t.pos.val ≤ x.2.pos.val
  | _, _ => False

/-- A read of at least one octet. -/
theorem ReadsTls.shrinks {α β : Type} {t : mtc.Tls} {rel : α → β → Prop} {a : α} {t' : mtc.Tls}
    {b : β} {rest : Bytes} (h : ReadsTls t rel (some a, t') (some (b, rest))) :
    rest.length = t.input.length - t'.pos.val ∧ rel a b ∧ TlsOk t' ∧ tls t' = rest ∧
      t'.input = t.input := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  simp only at h1 h2 h3 h4
  exact ⟨by rw [← h3, tls_length, h4], h1, h2, h3, h4⟩

theorem tls_is_empty (t : mtc.Tls) (h : TlsOk t) :
    mtc.Tls.is_empty t = ok (decide (tls t = [])) := by
  unfold mtc.Tls.is_empty
  simp only
  congr 1
  rw [decide_eq_decide, ← List.length_eq_zero_iff, tls_length]
  unfold TlsOk at h
  have hl : t.input.val.length = t.input.length := rfl
  constructor
  · intro e; rw [e]; simp
  · intro e; apply UScalar.eq_of_val_eq; simp; omega

theorem shift8_or_u64 (v i : Std.U64) (o : Std.U8) (h : v.val < 2 ^ 56)
    (hi : i.val = v.val <<< 8 % U64.size) :
    (i ||| core.convert.num.FromU64U8.from o).val = 256 * v.val + o.val := by
  simp only [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq, hi]
  have hs : v.val <<< 8 % U64.size = v.val <<< 8 := by
    have : U64.size = 2 ^ 64 := by rw [U64.size, U64.numBits]; rfl
    apply Nat.mod_eq_of_lt; rw [this, Nat.shiftLeft_eq]; omega
  have ho : o.val < 2 ^ 8 := by scalar_tac
  rw [hs, ← Nat.shiftLeft_add_eq_or_of_lt ho]
  simp only [Nat.shiftLeft_eq]; omega

theorem uint_loop_spec (s : Slice Std.U8) (i n : Std.Usize) (hn : n.val ≤ 8)
    (hi : i.val + n.val ≤ s.length) :
    mtc.Tls.uint_loop s i n 0#u64 0#usize ⦃ r =>
      r.val = octetsToNat ((suffix s i.val).take n.val) ⦄ := by
  unfold mtc.Tls.uint_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.val = octetsToNat ((suffix s i.val).take x.2.val))
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv ⊢
    unfold mtc.Tls.uint_loop.body
    have hmax : s.length ≤ Usize.max := s.property
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      have hsmall : v.val < 2 ^ 56 := by
        rw [hv]
        have h1 := octetsToNat_lt ((suffix s i.val).take j.val)
        have h2 : ((suffix s i.val).take j.val).length ≤ 7 := by rw [List.length_take]; omega
        have h3 : 256 ^ ((suffix s i.val).take j.val).length ≤ 256 ^ 7 :=
          Nat.pow_le_pow_right (by decide) h2
        have h4 : (256 : Nat) ^ 7 = 2 ^ 56 := by norm_num
        omega
      step as ⟨i2, hi2, _⟩
      step as ⟨i3, hi3⟩
      rw [index_usize_spec s i3 (by omega), bind_ok]
      simp only [lift, bind_ok]
      have hval := shift8_or_u64 v i2 (s.val[i3.val]!) hsmall hi2
      step as ⟨i6, hi6⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hval, hi6, take_succ_suffix s _ _ (by omega), octetsToNat_append, byte_toNat, hv, hi3]
    · rename_i hge
      have : j.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hv, this]
  · exact ⟨by simp, by simp [octetsToNat]⟩

theorem uint_spec (t : mtc.Tls) (h : TlsOk t) (n : Std.Usize) (hn : n.val ≤ 8) :
    mtc.Tls.uint t n ⦃ x => ReadsTls t (fun a b => b = a.val) x (readUint n.val (tls t)) ∧
      ∀ a, x.1 = some a → x.2.pos.val = t.pos.val + n.val ⦄ := by
  unfold mtc.Tls.uint readUint
  unfold TlsOk at h
  have hmax : t.input.length ≤ Usize.max := t.input.property
  have hl : (Slice.len t.input).val = t.input.length := by simp
  step as ⟨i1, hi1⟩
  rw [tls_length]
  by_cases hlt : i1 < n
  · rw [ite_eq_left hlt]
    have : t.input.length - t.pos.val < n.val := by scalar_tac
    rw [ite_eq_left this]
    simp [WP.spec_ok, ReadsTls]
  · rw [ite_eq_right hlt]
    have : ¬ t.input.length - t.pos.val < n.val := by scalar_tac
    rw [ite_eq_right this]
    refine WP.spec_bind (uint_loop_spec t.input t.pos n hn (by omega)) ?_
    intro v hv
    step as ⟨i2, hi2⟩
    refine ⟨⟨hv.symm, ?_, ?_, rfl, ?_⟩, ?_⟩
    · show i2.val ≤ t.input.length; omega
    · show suffix t.input i2.val = _; rw [hi2, tls, suffix_drop]
    · show t.pos.val ≤ i2.val; omega
    · rintro a -; rw [hi2]

/-- What the octets of a sub-slice of the input are. -/
theorem vector_spec (t : mtc.Tls) (h : TlsOk t) (n lo hi : Std.Usize) (hn : 0 < n.val)
    (hn3 : n.val ≤ 3) :
    mtc.Tls.vector t n lo hi ⦃ x =>
      ReadsTls t (fun a b => b = bytes a.val) x (readVector n.val lo.val hi.val (tls t)) ∧
      ∀ a, x.1 = some a → x.2.pos.val = t.pos.val + n.val + a.length ⦄ := by
  unfold mtc.Tls.vector readVector
  refine WP.spec_bind (uint_spec t h n (by omega)) ?_
  rintro ⟨o, t1⟩ ⟨hr, hp⟩
  cases hu : readUint n.val (tls t) with
  | none =>
    rw [hu] at hr
    cases o with
    | some a => exact hr.elim
    | none =>
      simp [WP.spec_ok, ReadsTls]
  | some y =>
    obtain ⟨v, rest⟩ := y
    rw [hu] at hr
    cases o with
    | none => exact hr.elim
    | some a =>
      obtain ⟨rfl, ht1, hrest, hin, hle⟩ := hr
      simp only at ht1 hrest hin hle
      have hp' := hp a rfl
      simp only at hp'
      have hav : a.val < 2 ^ 24 := by
        have : a.val = octetsToNat ((tls t).take n.val) := by
          unfold readUint at hu
          split at hu
          · cases hu
          · simp only [Option.some.injEq, Prod.mk.injEq] at hu
            exact hu.1.symm
        rw [this]
        have h1 := octetsToNat_lt ((tls t).take n.val)
        have h2 : ((tls t).take n.val).length ≤ 3 := by rw [List.length_take]; omega
        have h3 : 256 ^ ((tls t).take n.val).length ≤ 256 ^ 3 := Nat.pow_le_pow_right (by decide) h2
        have h4 : (256 : Nat) ^ 3 = 2 ^ 24 := by norm_num
        omega
      have hum : 2 ^ 24 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
      change (Std.bind (core.option.Option.Insts.CoreOpsTry_traitTry.branch (some a)) _) ⦃ _ ⦄
      rw [branch_some, bind_ok]
      simp only
      have hconv : Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from a ⦃ r =>
          ∃ u : Std.Usize, r = .Ok u ∧ u.val = a.val ⦄ := by
        unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
        have hb : a.val < 2 ^ UScalarTy.Usize.numBits := by
          have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          rcases System.Platform.numBits_eq with h | h <;> rw [this, h] <;> omega
        have hle : a.val ≤ UScalar.max .Usize := by
          have := Nat.le_sub_one_of_lt hb
          simpa only [UScalar.max] using this
        rw [ite_eq_left hle]
        simp only [WP.spec_ok]
        exact ⟨_, rfl, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hb⟩
      refine WP.spec_bind hconv ?_
      rintro _ ⟨u, rfl, hua⟩
      simp only [core.result.Result.ok, branch_some, bind_ok, Option.bind_eq_bind, Option.bind_some]
      unfold TlsOk at ht1
      have hmax : t1.input.length ≤ Usize.max := t1.input.property
      have hl : (Slice.len t1.input).val = t1.input.length := by simp
      have hrl : rest.length = t1.input.length - t1.pos.val := by rw [← hrest, tls_length]
      by_cases h1 : a.val < lo.val
      · rw [ite_eq_left (show u < lo by scalar_tac), ite_eq_left (Or.inl h1)]
        simp [WP.spec_ok, ReadsTls]
      rw [ite_eq_right (show ¬ u < lo by scalar_tac)]
      by_cases h2 : hi.val < a.val
      · rw [ite_eq_left (show u > hi by scalar_tac), ite_eq_left (Or.inr (Or.inl h2))]
        simp [WP.spec_ok, ReadsTls]
      rw [ite_eq_right (show ¬ u > hi by scalar_tac)]
      step as ⟨i1, hi1⟩
      by_cases h3 : rest.length < a.val
      · rw [ite_eq_left (show i1 < u by scalar_tac), ite_eq_left (Or.inr (Or.inr h3))]
        simp [WP.spec_ok, ReadsTls]
      rw [ite_eq_right (show ¬ i1 < u by scalar_tac), ite_eq_right (by omega)]
      step as ⟨i2, hi2⟩
      have hslice : t1.input.val.slice t1.pos.val i2.val =
          (t1.input.val.drop t1.pos.val).take u.val := by
        rw [List.slice, hi2, Nat.add_sub_cancel_left]
      refine WP.spec_bind (Pₘ := fun s : Slice Std.U8 =>
        s.val = (t1.input.val.drop t1.pos.val).take u.val) ?_ ?_
      · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index]
        rw [ite_eq_left ⟨show t1.pos.val ≤ i2.val by omega, show i2.val ≤ t1.input.length by omega⟩]
        simp only [WP.spec_ok, Slice.from_val]
        exact hslice
      · intro s hs
        simp only [WP.spec_ok]
        have hsl : s.length = u.val := by
          show s.val.length = _
          have : t1.input.val.length = t1.input.length := rfl
          rw [hs, List.length_take, List.length_drop]; omega
        refine ⟨⟨?_, ?_, ?_, hin, ?_⟩, ?_⟩
        · show rest.take a.val = bytes s.val
          rw [hs, ← hrest, ← hua, tls, suffix]; simp
        · show i2.val ≤ t1.input.length; omega
        · show suffix t1.input i2.val = rest.drop a.val
          rw [← hrest, tls, suffix_drop, hi2, hua]
        · show t.pos.val ≤ i2.val; omega
        · rintro b ⟨⟩
          show i2.val = _
          omega

end X509Verify
