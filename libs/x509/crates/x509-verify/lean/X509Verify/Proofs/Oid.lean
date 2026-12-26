import X509Verify.Proofs.Prims

/-!
# OBJECT IDENTIFIER and RELATIVE-OID contents (X.690 §8.19, §8.20)

`subidentifier_at`, `check_oid` and `check_relative_oid` of `src/der.rs`, proven on the
extracted code for every input: each refuses what the specification's `Der.decodeOid` and
`Der.decodeRelativeOid` refuse, with the same refusal, and `subidentifier_at` returns the
specification's next subidentifier. The specification's `subidentifiers` takes one unit of fuel
per octet, so the proofs run it with one more unit than the octets it reads, as `decodeOid` does.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

/-- The specification's subidentifiers of `l`, with the fuel `decodeOid` gives them. -/
def subs (acc : Option Nat) (l : Bytes) : Except X509.Spec.Der.Error (List Nat) :=
  subidentifiers (l.length + 1) acc l

theorem subs_nil_none : subs none [] = pure [] := rfl

theorem subs_nil_some (v : Nat) : subs (some v) [] = throw .oidTruncated := rfl

theorem subs_cons (acc : Option Nat) (b : UInt8) (rest : Bytes) :
    subs acc (b :: rest) = do
      if acc.isNone ∧ b = 0x80 then throw .oidNotMinimal
      let v := 128 * acc.getD 0 + b.toNat % 128
      if v ≥ 2 ^ maxArcBits then throw .oidArcOverflow
      if b.toNat ≥ 128 then subs (some v) rest
      else return v :: (← subs none rest) := by
  simp only [subs, List.length_cons]
  rw [subidentifiers]

theorem arc_shift_limit : der.ARC_SHIFT_LIMIT ⦃ x => x.val = 2 ^ 121 ⦄ := by
  unfold der.ARC_SHIFT_LIMIT der.MAX_ARC_BITS
  step as ⟨i, hi⟩
  step as ⟨x, hx, _⟩
  rw [hx, hi, U128.size, U128.numBits]; decide

theorem shift7_or_u128 (v i3 : Std.U128) (o : Std.U8) (h : v.val < 2 ^ 121)
    (h3 : i3.val = v.val <<< 7 % U128.size) :
    (i3 ||| core.convert.num.FromU128U8.from (o &&& 127#u8)).val = 128 * v.val + o.val % 128 := by
  simp only [UScalar.val_or, core.convert.num.FromU128U8.from_val_eq, UScalar.val_and]
  have h127 : (127#u8 : Std.U8).val = 2^7 - 1 := by rfl
  rw [h127, Nat.and_two_pow_sub_one_eq_mod, h3]
  have hs : v.val <<< 7 % U128.size = v.val <<< 7 := by
    have : U128.size = 2 ^ 128 := by rw [U128.size, U128.numBits]; rfl
    apply Nat.mod_eq_of_lt; rw [this, Nat.shiftLeft_eq]; omega
  rw [hs, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simp only [Nat.shiftLeft_eq]; omega

/-- What `subidentifier_at` returns from position `pos` stands for the specification's
subidentifiers there: the first, and the position where the rest start. -/
def SubRel (c : Slice Std.U8) (pos : Nat)
    (r : core.result.Result (Std.U128 × Std.Usize) der.DerError)
    (s : Except X509.Spec.Der.Error (List Nat)) : Prop :=
  match r with
  | .Ok (v, next) => pos < next.val ∧ next.val ≤ c.length ∧
      s = (subs none (suffix c next.val) >>= fun l => pure (v.val :: l))
  | .Err e => s = .error (err e)

theorem subidentifier_at_loop_spec (c : Slice Std.U8) (value : Std.U128) (i : Std.Usize)
    (hi : i.val ≤ c.length) :
    der.subidentifier_at_loop c value i ⦃ r =>
      SubRel c i.val r (subs (some value.val) (suffix c i.val)) ⦄ := by
  unfold der.subidentifier_at_loop
  apply loop.spec_decr_nat (fun (s : Std.U128 × Std.Usize) => c.length - s.2.val)
    (fun s => i.val ≤ s.2.val ∧ s.2.val ≤ c.length ∧
      subs (some s.1.val) (suffix c s.2.val) = subs (some value.val) (suffix c i.val))
  · rintro ⟨v, j⟩ ⟨hij, hj, heq⟩
    simp only at hij hj heq ⊢
    rw [← heq]
    unfold der.subidentifier_at_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      rw [index_usize_spec c j hlt', bind_ok, suffix_cons c _ hlt', subs_cons]
      step with arc_shift_limit as ⟨lim, hlim⟩
      generalize hx : c.val[j.val]! = x
      have hx256 : x.val < 256 := by scalar_tac
      simp only [Option.isNone_some, Bool.false_eq_true, false_and, ite_false, Option.getD_some,
        byte_toNat, maxArcBits]
      split
      · rename_i hge
        have : v.val ≥ 2 ^ 121 := by rw [← hlim]; scalar_tac
        have : 128 * v.val + x.val % 128 ≥ 2 ^ 128 := by omega
        rw [if_pos this]; simp [SubRel]
      · rename_i hlt2
        have hv : v.val < 2 ^ 121 := by rw [← hlim]; scalar_tac
        have : ¬ 128 * v.val + x.val % 128 ≥ 2 ^ 128 := by omega
        simp only [this, ite_false]
        step as ⟨i3, hi3, _⟩
        simp only [lift, bind_tc_ok]
        have hval := shift7_or_u128 v i3 x hv hi3
        step as ⟨i6, hi6⟩
        split
        · rename_i hsmall
          have : ¬ x.val ≥ 128 := by scalar_tac
          simp only [this, ite_false, WP.spec_ok, SubRel]
          refine ⟨by scalar_tac, by scalar_tac, ?_⟩
          rw [hval, hi6]; rfl
        · rename_i hbig
          have : x.val ≥ 128 := by scalar_tac
          simp only [this, ite_true, WP.spec_ok]
          refine ⟨by omega, by scalar_tac, by rw [hval, hi6], by scalar_tac⟩
    · rename_i hge
      have : j.val = c.length := by scalar_tac
      rw [this, suffix_nil c _ (le_refl _), subs_nil_some]
      simp [SubRel]
  · exact ⟨le_refl _, hi, rfl⟩

/-- `subidentifier_at` reads the specification's first subidentifier from `pos`. -/
theorem subidentifier_at_spec (c : Slice Std.U8) (pos : Std.Usize) (h : pos.val < c.length) :
    der.subidentifier_at c pos ⦃ r => SubRel c pos.val r (subs none (suffix c pos.val)) ⦄ := by
  unfold der.subidentifier_at
  dsimp only
  rw [massert, if_pos (by scalar_tac), bind_ok, index_usize_spec c pos h, bind_ok,
    suffix_cons c _ h]
  generalize hx : c.val[pos.val]! = x
  split
  · rename_i h80
    have : byte x = 0x80 := by rw [h80]; rfl
    simp [subs_cons, this, SubRel]
  · rename_i h80
    have h80' : byte x ≠ 0x80 := by
      intro h; apply h80; apply byte_injective; rw [h]; rfl
    have hsame : subs none (byte x :: suffix c (pos.val + 1)) =
        subs (some (0#u128 : Std.U128).val) (byte x :: suffix c (pos.val + 1)) := by
      simp [subs_cons, h80']
    have hloop := subidentifier_at_loop_spec c 0#u128 pos (by omega)
    rw [suffix_cons c _ h, hx] at hloop
    rw [hsame]; exact hloop

theorem check_oid_loop_spec (c : Slice Std.U8) (pos : Std.Usize) (hp : pos.val ≤ c.length) :
    der.check_oid_loop c pos ⦃ r => match r with
      | .Ok () => ∃ l, (pos.val < c.length → l ≠ []) ∧ subs none (suffix c pos.val) = .ok l
      | .Err e => subs none (suffix c pos.val) = .error (err e) ⦄ := by
  unfold der.check_oid_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize) => c.length - p.val)
    (fun p => pos.val ≤ p.val ∧ p.val ≤ c.length ∧ ∃ pre : List Nat,
      (pos.val < p.val → pre ≠ []) ∧
      subs none (suffix c pos.val) = (subs none (suffix c p.val) >>= fun l => pure (pre ++ l)))
  · rintro p ⟨hpp, hpl, pre, hpre, heq⟩
    unfold der.check_oid_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : p.val < c.length := by scalar_tac
      step with subidentifier_at_spec c p hlt' as ⟨r, hr⟩
      rcases r with ⟨v, next⟩ | e
      · obtain ⟨hn1, hn2, hs⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          uncurry_apply_pair, WP.spec_ok]
        refine ⟨by omega, hn2, ⟨pre ++ [v.val], by simp, ?_⟩, by omega⟩
        rw [heq, hs]
        cases subs none (suffix c next.val) <;> simp
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rw [heq, hr]; simp
    · rename_i hge
      have : p.val = c.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨pre, fun h => hpre (by omega), ?_⟩
      rw [heq, this, suffix_nil c _ (le_refl _), subs_nil_none]
      simp
  · exact ⟨le_refl _, hp, [], fun h => absurd h (lt_irrefl _), by
      cases subs none (suffix c pos.val) <;> simp⟩

/-- `check_oid` refuses what `Der.decodeOid` refuses, with the same refusal. -/
theorem check_oid_spec (c : Slice Std.U8) :
    der.check_oid c ⦃ r => Agrees (fun _ _ => True) r (decodeOid (bytes c.val)) ⦄ := by
  unfold der.check_oid
  rw [slice_is_empty, bind_ok]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h, decodeOid, bytes]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    have hne : (bytes c.val).isEmpty = false := by simp [bytes, h]
    have hpos : 0 < c.length := by
      simp only [Slice.length]; exact List.length_pos_iff.mpr h
    have hsub : subidentifiers ((bytes c.val).length + 1) none (bytes c.val) =
        subs none (suffix c 0) := by simp [subs, suffix]
    apply WP.spec_mono (check_oid_loop_spec c 0#usize (by simp))
    intro r hr
    simp only [decodeOid, hne, Bool.false_eq_true, ite_false, hsub]
    rcases r with ⟨⟩ | e
    · obtain ⟨l, hl, hs⟩ := hr
      have hl' := hl hpos
      rw [show ((0#usize : Std.Usize).val) = 0 from rfl] at hs
      rw [hs]
      cases l with
      | nil => exact absurd rfl hl'
      | cons s rest => simp
    · rw [show ((0#usize : Std.Usize).val) = 0 from rfl] at hr
      rw [hr]; simp

/-- `check_relative_oid` refuses what `Der.decodeRelativeOid` refuses, with the same refusal. -/
theorem check_relative_oid_spec (c : Slice Std.U8) :
    der.check_relative_oid c ⦃ r =>
      Agrees (fun _ _ => True) r (decodeRelativeOid (bytes c.val)) ⦄ := by
  unfold der.check_relative_oid der.check_oid
  rw [slice_is_empty, bind_ok]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h, decodeRelativeOid, bytes]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    have hne : (bytes c.val).isEmpty = false := by simp [bytes, h]
    have hsub : subidentifiers ((bytes c.val).length + 1) none (bytes c.val) =
        subs none (suffix c 0) := by simp [subs, suffix]
    apply WP.spec_mono (check_oid_loop_spec c 0#usize (by simp))
    intro r hr
    simp only [decodeRelativeOid, hne, Bool.false_eq_true, ite_false, hsub]
    rw [show ((0#usize : Std.Usize).val) = 0 from rfl] at hr
    rcases r with ⟨⟩ | e
    · obtain ⟨l, _, hs⟩ := hr
      rw [hs]; simp
    · rw [hr]; simp

end X509Verify
