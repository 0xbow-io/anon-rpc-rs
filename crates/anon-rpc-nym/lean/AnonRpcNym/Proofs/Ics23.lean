/-
ICS-23 existence proofs (cosmos/ics23, `proofs.go` and `ops.go`): the leaf hashes
`prefix ‖ varint(len key) ‖ key ‖ varint(32) ‖ sha256(value)`, each inner step hashes
`prefix ‖ child ‖ suffix`, and the root is the fold of the inner steps over the leaf hash. SHA-256
is the opaque `sha256Of`.
-/
import AnonRpcNym.Proofs.Octets
open Aeneas Aeneas.Std Result ControlFlow

namespace AnonRpcNym.Ics23
open anon_rpc_nym AnonRpcNym.Proofs

/-- The protobuf unsigned varint of `n`: seven bits a byte, low group first, the high bit set on
every byte but the last. -/
def varint (n : Nat) : List Nat :=
  if n < 128 then [n] else (n % 128 + 128) :: varint (n / 128)
termination_by n
decreasing_by omega

theorem varint_lt (n : Nat) : n < 128 → varint n = [n] := by
  intro h; rw [varint]; simp [h]

theorem varint_ge (n : Nat) : ¬ n < 128 → varint n = (n % 128 + 128) :: varint (n / 128) := by
  intro h; rw [varint]; simp [h]

theorem varint_length (k : Nat) : ∀ n, n < 128 ^ (k + 1) → (varint n).length ≤ k + 1 := by
  induction k with
  | zero => intro n hn; rw [varint_lt n (by simpa using hn)]; simp
  | succ k ih =>
    intro n hn
    by_cases h : n < 128
    · rw [varint_lt n h]; simp
    · rw [varint_ge n h, List.length_cons]
      have := ih (n / 128) (by rw [Nat.pow_succ] at hn; omega)
      omega

@[step] theorem try_from_u8_spec (i : Std.U64) (h : i.val < 256) :
    U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from i
      ⦃ r => ∃ x : Std.U8, r = .Ok x ∧ x.val = i.val ⦄ := by
  unfold U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  rw [if_pos (by scalar_tac)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  omega

theorem and127 (x : Nat) : x &&& 127 = x % 128 := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem or128 (x : Nat) (h : x < 128) : x ||| 128 = x + 128 := by
  rw [Nat.lor_comm, show (128 : Nat) = 1 <<< 7 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt h]
  simp [Nat.shiftLeft_eq]; omega

theorem body_spec (out : Array Std.U8 10#usize) (value : Std.U64) (used : Std.Usize)
    (hu : used.val < 10) :
    dir.ics23.var_proto_len_loop.body out value used ⦃ r => match r with
      | done (out', used') => value.val < 128 ∧ used'.val = used.val + 1 ∧
          out'.val.map (·.val) = (out.val.map (·.val)).set used.val value.val
      | cont (out', value', used') => ¬ value.val < 128 ∧ value'.val = value.val / 128 ∧
          used'.val = used.val + 1 ∧
          out'.val.map (·.val) = (out.val.map (·.val)).set used.val (value.val % 128 + 128) ⦄ := by
  unfold dir.ics23.var_proto_len_loop.body
  have hl : out.val.length = 10 := by simp
  step*
  subst_vars
  have hx : x.val = value.val % 128 := by
    rw [r_post1, i1_post, UScalar.val_and, show (127#u64).val = 127 from rfl, and127]
  have hv1 : value1.val = value.val / 128 := by
    rw [value1_post, Nat.shiftRight_eq_div_pow]
  have hsl : s1.val.length = 10 := by rw [s1_post]; exact hl
  by_cases hz : value1 = 0#u64
  · have hz' : value1.val = 0 := by rw [hz]; rfl
    have hv : value.val < 128 := by omega
    simp only [hz, ite_true, core.result.Result.unwrap_or]
    step*
    refine ⟨hv, by omega, ?_⟩
    rw [from_slice_set _ _ _ _ hsl, s1_post, List.map_set, hx, Nat.mod_eq_of_lt hv]
  · have hz' : value1.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have hv : ¬ value.val < 128 := by omega
    simp only [hz, ite_false, core.result.Result.unwrap_or]
    step*
    refine ⟨hv, hv1, by omega, ?_⟩
    rw [from_slice_set _ _ _ _ hsl, s1_post, List.map_set]
    congr 1
    rw [x_post, UScalar.val_or, hx, show (128#u8).val = 128 from rfl, or128 _ (by omega)]

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set, List.length_append, List.length_singleton] at h1 h2
    rw [List.getElem_take, List.getElem_set]
    by_cases hj : j = i
    · subst hj; simp
    · rw [if_neg (Ne.symm hj), List.getElem_append_left (by simp; omega), List.getElem_take]

theorem loop_spec (n : Nat) (out : Array Std.U8 10#usize) (value : Std.U64) (used : Std.Usize)
    (hinv : used.val + (varint value.val).length ≤ 10 ∧
      (out.val.map (·.val)).take used.val ++ varint value.val = varint n) :
    dir.ics23.var_proto_len_loop out value used
      ⦃ out' used' => used'.val ≤ 10 ∧ (out'.val.map (·.val)).take used'.val = varint n ⦄ := by
  unfold dir.ics23.var_proto_len_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.U8 10#usize × Std.U64 × Std.Usize) => 10 - p.2.2.val)
    (fun p => p.2.2.val + (varint p.2.1.val).length ≤ 10 ∧
      (p.1.val.map (·.val)).take p.2.2.val ++ varint p.2.1.val = varint n)
  · rintro ⟨o, v, u⟩ ⟨hlen, heq⟩
    simp only at hlen heq
    have hpos : 1 ≤ (varint v.val).length := by
      by_cases h : v.val < 128
      · rw [varint_lt _ h]; simp
      · rw [varint_ge _ h]; simp
    have hu : u.val < 10 := by omega
    have hol : (o.val.map (·.val)).length = 10 := by simp
    apply WP.spec_mono (body_spec o v u hu)
    rintro r hr
    match r, hr with
    | done (o', u'), ⟨hv, hu', ho'⟩ =>
      simp only
      rw [varint_lt _ hv] at heq hlen
      refine ⟨by omega, ?_⟩
      rw [hu', ho', take_set_succ _ _ _ (by omega)]
      exact heq
    | cont (o', v', u'), ⟨hv, hv', hu', ho'⟩ =>
      simp only
      rw [varint_ge _ hv, ← hv'] at heq hlen
      simp only [List.length_cons] at hlen
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hu', ho', take_set_succ _ _ _ (by omega), List.append_assoc]
      exact heq
  · exact hinv

theorem u64_lt (x : Std.U64) : x.val < 2 ^ 64 := by scalar_tac

@[step] theorem var_proto_len_spec (len : Std.Usize) (out : Array Std.U8 10#usize) :
    dir.ics23.var_proto_len len out ⦃ s _ => s.val.map (·.val) = varint len.val ⦄ := by
  unfold dir.ics23.var_proto_len
  step as ⟨value, value_post⟩
  have hv : value.val = len.val := by
    rw [value_post]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have hb := UScalar.hBounds len
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rcases System.Platform.numBits_eq with h | h <;> rw [this, h] at hb <;> omega
  have hlen := varint_length 9 value.val (by have := u64_lt value; omega)
  apply WP.spec_bind (loop_spec len.val out value 0#usize ⟨by simp; omega, by simp [hv]⟩)
  rintro ⟨out1, used⟩ ⟨hu, hres⟩
  simp [lift, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Array.to_slice,
    Slice.length, hu, ← hres, List.slice, List.map_take, core.option.Option.unwrap_or]

/-- An inner step: SHA-256 of `prefix ‖ child ‖ suffix`. -/
def innerHash (step : dir.ics23.Inner) (child : Array Std.U8 32#usize) : Array Std.U8 32#usize :=
  sha256Of (step.prefix.val ++ child.val ++ step.suffix.val)

/-- The root of a path over a leaf hash: the inner steps folded from the leaf up. -/
def rootOf (path : List dir.ics23.Inner) (leaf : Array Std.U8 32#usize) : Array Std.U8 32#usize :=
  path.foldl (fun node step => innerHash step node) leaf

/-- The octets the leaf hashes: the leaf prefix, the varint length and the key, then the varint
length and the SHA-256 of the value. -/
def leafPreimage (pre key value : List Std.U8) : List Std.U8 :=
  pre ++ bytesOf (varint key.length) ++ key ++ bytesOf (varint 32) ++ (sha256Of value).val

theorem rootOf_append_one (l : List dir.ics23.Inner) (step : dir.ics23.Inner)
    (leaf : Array Std.U8 32#usize) : rootOf (l ++ [step]) leaf = innerHash step (rootOf l leaf) := by
  simp [rootOf, List.foldl_append]

@[step] theorem sha256_spec (parts : Slice (Slice Std.U8)) :
    dir.hash.sha256 parts ⦃ r => r = sha256Of (parts.val.flatMap (·.val)) ⦄ := by
  simp [dir.hash.sha256]

theorem fold_path_spec (path : Slice dir.ics23.Inner) (leaf : Array Std.U8 32#usize) :
    dir.ics23.fold_path dir.ics23.Inner.Insts.Anon_rpc_nymDirIcs23PathStep path leaf
      ⦃ r => r = rootOf path.val leaf ⦄ := by
  unfold dir.ics23.fold_path dir.ics23.fold_path_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Array Std.U8 32#usize) => path.length - p.1.val)
    (fun p => p.1.val ≤ path.length ∧ p.2 = rootOf (path.val.take p.1.val) leaf)
  · rintro ⟨i, node⟩ ⟨hi, hn⟩
    simp only at hi hn
    unfold dir.ics23.fold_path_loop.body
    by_cases hlt : i.val < path.length
    · step*
      subst_vars
      simp only [dir.ics23.Inner.Insts.Anon_rpc_nymDirIcs23PathStep.hash_over, dir.hash.sha256, lift,
        Std.bind_ok]
      step*
      rename_i hstep
      simp only [Option.some.injEq] at hstep
      subst hstep
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [index1_post, List.take_succ_eq_append_getElem (by simpa [Slice.length] using hlt),
        rootOf_append_one]
      simp [innerHash, rootOf, Array.val_to_slice, Array.make]
    · apply WP.spec_bind (slice_get_none_spec _ _ (by omega))
      rintro o rfl
      simp only [WP.spec_ok]
      refine hn.trans ?_
      rw [List.take_of_length_le (by simp [Slice.length] at hi hlt ⊢; omega)]
  · exact ⟨by simp, by simp [rootOf]⟩

/-- `existence_root` equals the specification fold: the inner steps of the path over the leaf hash
of the key and the value. -/
theorem existence_root_spec (proof : dir.ics23.Existence) :
    dir.ics23.existence_root proof ⦃ r => match proof.leaf with
      | none => r = .Err .Spec
      | some leaf => if proof.key.val = [] ∨ proof.value.val = [] then r = .Err .Spec else
          r = .Ok (rootOf proof.path.val
            (sha256Of (leafPreimage leaf.prefix.val proof.key.val proof.value.val))) ⦄ := by
  unfold dir.ics23.existence_root
  cases hl : proof.leaf with
  | none =>
    simp [core.option.Option.as_ref, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
      hl]
    done
  | some leaf =>
    simp only [core.option.Option.as_ref, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bind_tc_ok]
    step*
    · have : proof.key.val = [] := by simp_all [Slice.length]
      simp [this]
    · have : proof.value.val = [] := by simp_all [Slice.length]
      simp [this]
    · have hk : proof.key.val ≠ [] := by simp_all [Slice.length]
      have hv : proof.value.val ≠ [] := by simp_all [Slice.length]
      step*
      apply WP.spec_bind (fold_path_spec _ _)
      intro a ha
      simp only [WP.spec_ok, hk, hv, or_self, ite_false, ha, alloc.vec.Vec.deref, Slice.from_val]
      congr 3
      have h1 : s1.val = bytesOf (varint proof.key.val.length) := by
        rw [← bytesOf_vals s1.val, s1_post]; rfl
      have h3 : s3.val = bytesOf (varint 32) := by
        rw [← bytesOf_vals s3.val, s3_post, s2_post]; simp [Slice.len, Array.val_to_slice]
      subst_vars
      simp [leafPreimage, Array.val_to_slice, Array.make, h1, h3]

/-- An accepted proof binds its key and value: `verify_existence` succeeds only when the proof
passes the spec's shape checks, carries the expected key and value, and the specification fold of
its path over the leaf hash of that key and value gives the expected root. -/
theorem verify_existence_sound (proof : dir.ics23.Existence) (spec : dir.ics23.Spec)
    (root : Array Std.U8 32#usize) (key value : Slice Std.U8)
    (h : dir.ics23.verify_existence proof spec root key value = ok (.Ok ())) :
    dir.ics23.check_spec proof spec = ok (.Ok ()) ∧ proof.key = key ∧ proof.value = value ∧
      ∃ leaf, proof.leaf = some leaf ∧
        rootOf proof.path.val (sha256Of (leafPreimage leaf.prefix.val key.val value.val)) = root := by
  obtain ⟨r, hr, hrP⟩ := exists_of_spec (existence_root_spec proof)
  unfold dir.ics23.verify_existence at h
  obtain ⟨shaped, hs, h⟩ := bind_eq_ok h
  simp only [slice_u8_eq, bind_tc_ok, Std.bind_ok, hr] at h
  cases shaped with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.bind_ok] at h
    by_cases hk : proof.key = key
    · by_cases hv : proof.value = value
      · simp only [hk, hv, decide_true, ite_true] at h
        subst hk hv
        refine ⟨hs, rfl, rfl, ?_⟩
        cases hl : proof.leaf with
        | none =>
          rw [hl] at hrP; simp only at hrP; subst hrP
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | some leaf =>
          rw [hl] at hrP; simp only at hrP
          refine ⟨leaf, rfl, ?_⟩
          split at hrP
          · subst hrP
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          · subst hrP
            simp only [Std.bind_ok, bind_tc_ok, array_u8_eq] at h
            by_cases he : rootOf proof.path.val (sha256Of (leafPreimage leaf.prefix.val proof.key.val proof.value.val)) = root
            · exact he
            · simp [he] at h
      · simp [hk, hv] at h
    · simp [hk] at h

end AnonRpcNym.Ics23
