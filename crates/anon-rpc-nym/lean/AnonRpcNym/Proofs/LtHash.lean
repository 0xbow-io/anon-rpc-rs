import AnonRpcNym.Proofs.Octets
open Aeneas Aeneas.Std Result ControlFlow

namespace AnonRpcNym.LtHash
open anon_rpc_nym AnonRpcNym.Proofs

@[step] theorem lanes_spec : dir.lthash.LTHASH_LANES ⦃ n => n.val = 1024 ⦄ := by
  unfold dir.lthash.LTHASH_LANES dir.hash.LTHASH_BYTES
  step*

theorem lift_from_le (a : Array Std.U8 2#usize) :
    lift (core.num.U16.from_le_bytes a) = ok (core.num.U16.from_le_bytes a) := rfl
theorem lift_to_le (x : Std.U16) :
    lift (core.num.U16.to_le_bytes x) = ok (core.num.U16.to_le_bytes x) := rfl
theorem lift_wrapping_add (x y : Std.U16) :
    lift (core.num.U16.wrapping_add x y) = ok (core.num.U16.wrapping_add x y) := rfl
theorem lift_to_slice_mut {n : Std.Usize} (a : Array Std.U8 n) :
    lift a.to_slice_mut = ok (a.to_slice, a.from_slice) := rfl

theorem add_body (e : Array Std.U8 2048#usize) (h : dir.lthash.LtHash16) (idx : Std.Usize)
    (hi : idx.val < 1024) :
    dir.lthash.LtHash16.add_expanded_loop.body e h idx ⦃ r => ∃ (h' : dir.lthash.LtHash16) (i' : Std.Usize),
      r = cont (h', i') ∧ i'.val = idx.val + 1 ∧
      h'.lanes.val = h.lanes.val.set idx.val (core.num.U16.wrapping_add h.lanes.val[idx.val]!
        (core.num.U16.from_le_bytes (Array.make 2#usize [e.val[2 * idx.val]!, e.val[2 * idx.val + 1]!]))) ⦄ := by
  have hl : h.lanes.val.length = 1024 := by simp
  have he : e.val.length = 2048 := by simp
  unfold dir.lthash.LtHash16.add_expanded_loop.body
  simp only [lift_from_le, lift_to_le, lift_wrapping_add, lift_to_slice_mut, bind_ok]
  step*
  subst_vars
  step*
  refine ⟨_, _, rfl, index1_post, ?_⟩
  have hsl : s.val.length = 1024 := by rw [s_post]; exact hl
  rw [from_slice_set _ _ _ _ hsl]
  simp only [s_post, Array.val_to_slice, i1_post, i2_post,
    getElem!_pos h.lanes.val idx.val (by omega), getElem!_pos e.val (2 * idx.val) (by omega),
    getElem!_pos e.val (2 * idx.val + 1) (by omega)]

theorem from_body (b : Array Std.U8 2048#usize) (lanes : Array Std.U16 1024#usize) (idx : Std.Usize)
    (hi : idx.val < 1024) :
    dir.lthash.LtHash16.from_bytes_loop.body b lanes idx ⦃ r =>
      ∃ (a : Array Std.U16 1024#usize) (i' : Std.Usize),
      r = cont (a, i') ∧ i'.val = idx.val + 1 ∧
      a.val = lanes.val.set idx.val (core.num.U16.from_le_bytes
        (Array.make 2#usize [b.val[2 * idx.val]!, b.val[2 * idx.val + 1]!])) ⦄ := by
  have hl : lanes.val.length = 1024 := by simp
  have he : b.val.length = 2048 := by simp
  unfold dir.lthash.LtHash16.from_bytes_loop.body
  simp only [lift_from_le, lift_to_le, lift_wrapping_add, lift_to_slice_mut, bind_ok]
  step*
  subst_vars
  step*
  refine ⟨_, _, rfl, index1_post, ?_⟩
  have hsl : s.val.length = 1024 := by rw [s_post]; exact hl
  rw [from_slice_set _ _ _ _ hsl]
  simp only [s_post, Array.val_to_slice, i1_post, i2_post,
    getElem!_pos b.val (2 * idx.val) (by omega), getElem!_pos b.val (2 * idx.val + 1) (by omega)]

theorem to_body (h : dir.lthash.LtHash16) (bytes : Array Std.U8 2048#usize) (idx : Std.Usize)
    (hi : idx.val < 1024) :
    dir.lthash.LtHash16.to_bytes_loop.body h bytes idx ⦃ r =>
      ∃ (a : Array Std.U8 2048#usize) (i' : Std.Usize),
      r = cont (a, i') ∧ i'.val = idx.val + 1 ∧
      a.val = (bytes.val.set (2 * idx.val) (core.num.U16.to_le_bytes h.lanes.val[idx.val]!).val[0]!).set
        (2 * idx.val + 1) (core.num.U16.to_le_bytes h.lanes.val[idx.val]!).val[1]! ⦄ := by
  have hl : h.lanes.val.length = 1024 := by simp
  have he : bytes.val.length = 2048 := by simp
  have h2 : ∀ x : Std.U16, (core.num.U16.to_le_bytes x).val.length = 2 := by simp
  unfold dir.lthash.LtHash16.to_bytes_loop.body
  simp only [lift_from_le, lift_to_le, lift_wrapping_add, lift_to_slice_mut, bind_ok]
  step*
  subst_vars
  step*
  subst_vars
  step*
  subst_vars
  step*
  refine ⟨_, _, rfl, index1_post, ?_⟩
  rw [from_slice_set _ _ _ _ (to_slice_length _), Array.val_to_slice,
    from_slice_set _ _ _ _ (to_slice_length _), Array.val_to_slice]
  simp only [Array.val_to_slice, i1_post, i2_post, getElem!_pos h.lanes.val idx.val (by omega)]
  simp only [h2, getElem!_pos (core.num.U16.to_le_bytes _).val 0 (by simp [h2]),
    getElem!_pos (core.num.U16.to_le_bytes _).val 1 (by simp [h2])]

theorem get_set_ite {α : Type} [Inhabited α] (l : List α) (k j : Nat) (v : α) (hk : k < l.length) :
    (l.set k v)[j]! = if j = k then v else l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set, List.getElem!_eq_getElem?_getD]
  by_cases h : k = j
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

/-- The lane `add_expanded` writes at `j`. -/
def addLane (h : dir.lthash.LtHash16) (e : Array Std.U8 2048#usize) (j : Nat) : Std.U16 :=
  core.num.U16.wrapping_add h.lanes.val[j]!
    (core.num.U16.from_le_bytes (Array.make 2#usize [e.val[2 * j]!, e.val[2 * j + 1]!]))

theorem add_loop_spec (h : dir.lthash.LtHash16) (e : Array Std.U8 2048#usize) :
    dir.lthash.LtHash16.add_expanded_loop h e 0#usize
      ⦃ r => ∀ j < 1024, r.lanes.val[j]! = addLane h e j ⦄ := by
  unfold dir.lthash.LtHash16.add_expanded_loop
  apply loop.spec_decr_nat (fun (p : dir.lthash.LtHash16 × Std.Usize) => 1024 - p.2.val)
    (fun p => p.2.val ≤ 1024 ∧ ∀ j < 1024, p.1.lanes.val[j]! =
      if j < p.2.val then addLane h e j else h.lanes.val[j]!)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    by_cases hlt : i.val < 1024
    · apply WP.spec_mono (add_body e x i hlt)
      rintro r ⟨x', i', rfl, hi', hv⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      have hxl : x.lanes.val.length = 1024 := by simp
      simp only [hv, get_set_ite _ _ _ _ (show i.val < x.lanes.val.length by omega), hi']
      by_cases hji : j = i.val
      · subst hji
        have := hx i.val hj
        simp only [lt_irrefl, ite_false] at this
        simp only [ite_true, Nat.lt_succ_self, addLane, this]
      · simp only [hji, ite_false]
        rw [hx j hj]
        by_cases hjl : j < i.val
        · simp [hjl, show j < i.val + 1 by omega]
        · simp [hjl, show ¬ j < i.val + 1 by omega]
    · unfold dir.lthash.LtHash16.add_expanded_loop.body
      step*
  · refine ⟨by simp, ?_⟩
    simp


/-- The lane `from_bytes` reads at `j`. -/
def fromLane (b : Array Std.U8 2048#usize) (j : Nat) : Std.U16 :=
  core.num.U16.from_le_bytes (Array.make 2#usize [b.val[2 * j]!, b.val[2 * j + 1]!])

theorem from_loop_spec (b : Array Std.U8 2048#usize) :
    dir.lthash.LtHash16.from_bytes_loop b (Array.repeat 1024#usize 0#u16) 0#usize
      ⦃ r => ∀ j < 1024, r.val[j]! = fromLane b j ⦄ := by
  unfold dir.lthash.LtHash16.from_bytes_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U16 1024#usize × Std.Usize) => 1024 - p.2.val)
    (fun p => p.2.val ≤ 1024 ∧ ∀ j < 1024, p.1.val[j]! =
      if j < p.2.val then fromLane b j else 0#u16)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    by_cases hlt : i.val < 1024
    · apply WP.spec_mono (from_body b x i hlt)
      rintro r ⟨x', i', rfl, hi', hv⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      have hxl : x.val.length = 1024 := by simp
      simp only [hv, get_set_ite _ _ _ _ (show i.val < x.val.length by omega), hi']
      by_cases hji : j = i.val
      · subst hji
        simp only [ite_true, Nat.lt_succ_self, fromLane]
      · simp only [hji, ite_false]
        rw [hx j hj]
        by_cases hjl : j < i.val
        · simp [hjl, show j < i.val + 1 by omega]
        · simp [hjl, show ¬ j < i.val + 1 by omega]
    · unfold dir.lthash.LtHash16.from_bytes_loop.body
      step*
  · refine ⟨by simp, ?_⟩
    intro j hj
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp [hj]

/-- The octet `to_bytes` writes at `k`. -/
def toByte (h : dir.lthash.LtHash16) (k : Nat) : Std.U8 :=
  (core.num.U16.to_le_bytes h.lanes.val[k / 2]!).val[k % 2]!

theorem to_loop_spec (h : dir.lthash.LtHash16) :
    dir.lthash.LtHash16.to_bytes_loop h (Array.repeat 2048#usize 0#u8) 0#usize
      ⦃ r => ∀ k < 2048, r.val[k]! = toByte h k ⦄ := by
  unfold dir.lthash.LtHash16.to_bytes_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U8 2048#usize × Std.Usize) => 1024 - p.2.val)
    (fun p => p.2.val ≤ 1024 ∧ ∀ k < 2048, p.1.val[k]! =
      if k < 2 * p.2.val then toByte h k else 0#u8)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    simp only at hi hx
    by_cases hlt : i.val < 1024
    · apply WP.spec_mono (to_body h x i hlt)
      rintro r ⟨x', i', rfl, hi', hv⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      have hxl : x.val.length = 2048 := by simp
      simp only [hv, get_set_ite _ _ _ _ (show 2 * i.val + 1 < (x.val.set (2 * i.val) _).length by
        simp; omega), get_set_ite _ _ _ _ (show 2 * i.val < x.val.length by omega), hi']
      by_cases hk1 : k = 2 * i.val + 1
      · subst hk1
        simp only [ite_true, toByte, show (2 * i.val + 1) / 2 = i.val by omega,
          show (2 * i.val + 1) % 2 = 1 by omega, show 2 * i.val + 1 < 2 * (i.val + 1) by omega]
      · by_cases hk0 : k = 2 * i.val
        · subst hk0
          simp only [hk1, ite_false, ite_true, toByte, show 2 * i.val / 2 = i.val by omega,
            show 2 * i.val % 2 = 0 by omega, show 2 * i.val < 2 * (i.val + 1) by omega]
        · simp only [hk1, hk0, ite_false]
          rw [hx k hk]
          by_cases hkl : k < 2 * i.val
          · simp [hkl, show k < 2 * (i.val + 1) by omega]
          · simp [hkl, show ¬ k < 2 * (i.val + 1) by omega]
    · unfold dir.lthash.LtHash16.to_bytes_loop.body
      have hi4 : i.val = 1024 := by omega
      step*
      intro k hk
      rw [hx k hk, if_pos (by omega)]
  · refine ⟨by simp, ?_⟩
    intro k hk
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp [hk]


theorem u8_lt (x : Std.U8) : x.val < 256 := by scalar_tac

theorem addLane_val (h : dir.lthash.LtHash16) (e : Array Std.U8 2048#usize) (j : Nat) :
    (addLane h e j).val = (h.lanes.val[j]!.val + e.val[2 * j]!.val + 256 * e.val[2 * j + 1]!.val) % 2 ^ 16 := by
  simp only [addLane, core.num.U16.wrapping_add_val_eq, u16_from_le]
  simp only [UScalar.size, UScalarTy.numBits]
  omega

theorem fromLane_val (b : Array Std.U8 2048#usize) (j : Nat) :
    (fromLane b j).val = b.val[2 * j]!.val + 256 * b.val[2 * j + 1]!.val := u16_from_le _ _

theorem toByte_val (h : dir.lthash.LtHash16) (k : Nat) :
    (toByte h k).val = if k % 2 = 0 then h.lanes.val[k / 2]!.val % 256 else h.lanes.val[k / 2]!.val / 256 := by
  simp only [toByte, u16_to_le_get _ _ (Nat.mod_lt k (by omega))]

theorem from_bytes_spec (b : Array Std.U8 2048#usize) :
    dir.lthash.LtHash16.from_bytes b ⦃ r => ∀ j < 1024, r.lanes.val[j]! = fromLane b j ⦄ := by
  unfold dir.lthash.LtHash16.from_bytes
  apply WP.spec_bind (from_loop_spec b)
  intro lanes hl
  simpa using hl

theorem to_bytes_spec (h : dir.lthash.LtHash16) :
    dir.lthash.LtHash16.to_bytes h ⦃ r => ∀ k < 2048, r.val[k]! = toByte h k ⦄ := by
  unfold dir.lthash.LtHash16.to_bytes
  exact to_loop_spec h

theorem add_expanded_lanes (h : dir.lthash.LtHash16) (e : Array Std.U8 2048#usize) :
    h.add_expanded e ⦃ r => ∀ j < 1024, r.lanes.val[j]! = addLane h e j ⦄ := by
  unfold dir.lthash.LtHash16.add_expanded
  exact add_loop_spec h e

/-- `add_expanded` adds the 1,024 little-endian 16-bit lanes of the expansion to the state's lanes,
each modulo 2^16. -/
theorem add_expanded_spec (h : dir.lthash.LtHash16) (e : Array Std.U8 2048#usize) :
    h.add_expanded e ⦃ r => ∀ j < 1024, r.lanes.val[j]!.val =
      (h.lanes.val[j]!.val + e.val[2 * j]!.val + 256 * e.val[2 * j + 1]!.val) % 2 ^ 16 ⦄ := by
  apply WP.spec_mono (add_expanded_lanes h e)
  intro r hr j hj
  rw [hr j hj, addLane_val]

theorem lthash_ext {x y : dir.lthash.LtHash16} (h : ∀ j < 1024, x.lanes.val[j]! = y.lanes.val[j]!) :
    x = y := by
  cases x with | mk xl => cases y with | mk yl =>
  congr 1
  apply Std.Array.ext
  exact list_ext_bang 1024 (by simp) (by simp) h

/-- Adding two expansions gives the same state in either order, so the sum over a set of records
does not depend on the order of the records. -/
theorem add_expanded_comm (h : dir.lthash.LtHash16) (a b : Array Std.U8 2048#usize) :
    (do let x ← h.add_expanded a; x.add_expanded b) =
      (do let x ← h.add_expanded b; x.add_expanded a) := by
  obtain ⟨x, hx, hxv⟩ := exists_of_spec (add_expanded_spec h a)
  obtain ⟨y, hy, hyv⟩ := exists_of_spec (add_expanded_spec x b)
  obtain ⟨x', hx', hxv'⟩ := exists_of_spec (add_expanded_spec h b)
  obtain ⟨y', hy', hyv'⟩ := exists_of_spec (add_expanded_spec x' a)
  simp only [hx, hy, hx', hy', bind_tc_ok, Std.bind_ok]
  congr 1
  apply lthash_ext
  intro j hj
  apply UScalar.eq_of_val_eq
  rw [hyv j hj, hyv' j hj, hxv j hj, hxv' j hj]
  omega

/-- `to_bytes` inverts `from_bytes`. -/
theorem to_bytes_from_bytes (b : Array Std.U8 2048#usize) :
    (do let h ← dir.lthash.LtHash16.from_bytes b; h.to_bytes) = ok b := by
  obtain ⟨h, hh, hhv⟩ := exists_of_spec (from_bytes_spec b)
  obtain ⟨c, hc, hcv⟩ := exists_of_spec (to_bytes_spec h)
  simp only [hh, hc, bind_tc_ok, Std.bind_ok]
  congr 1
  apply Std.Array.ext
  apply list_ext_bang 2048 (by simp) (by simp)
  intro k hk
  apply UScalar.eq_of_val_eq
  rw [hcv k hk, toByte_val, hhv (k / 2) (by omega), fromLane_val]
  have h0 := u8_lt b.val[2 * (k / 2)]!
  have h1 := u8_lt b.val[2 * (k / 2) + 1]!
  by_cases hk2 : k % 2 = 0
  · rw [if_pos hk2, show 2 * (k / 2) = k by omega]
    rw [show 2 * (k / 2) = k by omega] at h0
    omega
  · rw [if_neg hk2, show 2 * (k / 2) + 1 = k by omega]
    rw [show 2 * (k / 2) + 1 = k by omega] at h1
    omega

/-- `from_bytes` inverts `to_bytes`. -/
theorem from_bytes_to_bytes (h : dir.lthash.LtHash16) :
    (do let b ← h.to_bytes; dir.lthash.LtHash16.from_bytes b) = ok h := by
  obtain ⟨c, hc, hcv⟩ := exists_of_spec (to_bytes_spec h)
  obtain ⟨g, hg, hgv⟩ := exists_of_spec (from_bytes_spec c)
  simp only [hc, hg, bind_tc_ok, Std.bind_ok]
  congr 1
  apply lthash_ext
  intro j hj
  apply UScalar.eq_of_val_eq
  rw [hgv j hj, fromLane_val, hcv (2 * j) (by omega), hcv (2 * j + 1) (by omega), toByte_val,
    toByte_val]
  simp only [show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
    show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, ite_true, one_ne_zero, ite_false]
  omega

end AnonRpcNym.LtHash
