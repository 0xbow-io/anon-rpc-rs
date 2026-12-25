/-
`response`: the head `read` found, its bytes copied and its field names lowercased in place.
-/
import Http1.Proofs.Head.Read
import Http1.Proofs.Fields
open Aeneas Aeneas.Std Result
open Http1.Head

namespace http1.HeadProof

/-! ## Lowercasing the names -/

theorem lower_lower (x : Nat) : lower (lower x) = lower x := by
  unfold lower; split_ifs <;> omega

/-- Whether `p` lies in the name of one of `fs`. -/
def inName (fs : List head.Field) (p : Nat) : Bool :=
  fs.any fun f => decide (f.name_start.val ≤ p ∧ p < f.name_end.val)

/-- `l` is `l0` with the octets in the names of `fs` lowercased. -/
def Lowered (l l0 : List Std.U8) (fs : List head.Field) : Prop :=
  ∀ p, (l[p]?).map (·.val) = (l0[p]?).map fun x => if inName fs p then lower x.val else x.val

theorem chainTo_ge {lo : Nat} {fs : List head.Field} {hi : Nat} (h : ChainTo lo fs hi) :
    ∀ f ∈ fs, lo ≤ f.name_start.val ∧ f.value_end.val ≤ hi := by
  induction fs generalizing lo with
  | nil => simp
  | cons g gs ih =>
    simp only [ChainTo] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · have := ih h.2.2.2.2
      cases gs with
      | nil => simp only [ChainTo] at h; omega
      | cons g' gs' =>
        have := this g' (by simp); simp only [ChainTo] at h; omega
    · have := ih h.2.2.2.2 f hf; omega

theorem chainTo_field {lo : Nat} {fs : List head.Field} {hi : Nat} (h : ChainTo lo fs hi) :
    ∀ f ∈ fs, f.name_start.val ≤ f.name_end.val ∧ f.name_end.val ≤ f.value_start.val ∧
      f.value_start.val ≤ f.value_end.val := by
  induction fs generalizing lo with
  | nil => simp
  | cons g gs ih =>
    simp only [ChainTo] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ih h.2.2.2.2 f hf

/-- No value octet lies in a name. -/
theorem chainTo_value {lo : Nat} {fs : List head.Field} {hi : Nat} (h : ChainTo lo fs hi) :
    ∀ f ∈ fs, ∀ p, f.value_start.val ≤ p → p < f.value_end.val → inName fs p = false := by
  induction fs generalizing lo with
  | nil => simp
  | cons g gs ih =>
    simp only [ChainTo] at h
    intro f hf p h1 h2
    have hge := chainTo_ge h.2.2.2.2
    simp only [inName, List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and,
      not_lt]
    rcases List.mem_cons.mp hf with rfl | hf
    · refine ⟨fun _ => by omega, ?_⟩
      have := ih h.2.2.2.2
      simp only [inName, List.any_eq_false, decide_eq_true_eq, not_and, not_lt]
      intro g' hg' h3
      have := hge g' hg'; omega
    · have hf' := hge f hf
      have hf2 := chainTo_field h.2.2.2.2 f hf
      refine ⟨fun _ => by omega, ?_⟩
      have := ih h.2.2.2.2 f hf p h1 h2
      simpa [inName] using this

theorem inName_snoc (fs : List head.Field) (f : head.Field) (p : Nat) :
    inName (fs ++ [f]) p = (inName fs p || decide (f.name_start.val ≤ p ∧ p < f.name_end.val)) := by
  simp [inName, List.any_append]

theorem index_val (x : Std.U32) : head.index x ⦃ i => i.val = x.val ⦄ := by
  unfold head.index Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
    core.num.tryFromUScalar
  have hx : x.val ≤ U32.max := by scalar_tac
  have hle : x.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    rcases Usize.bounds_eq with h | h <;> rw [h]
    · exact hx
    · have : U32.max ≤ U64.max := by simp [U32.max, U64.max, U32.numBits, U64.numBits]
      omega
  simp only [hle, ite_true, bind_ok, WP.spec_ok, core.result.Result.unwrap_or]
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.max_USize_eq] at hle
  simp only [Usize.max, Usize.numBits] at hle
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

theorem field_name_spec (f : head.Field) :
    head.Field.name f ⦃ r => r.start.val = f.name_start.val ∧ r.end.val = f.name_end.val ⦄ := by
  unfold head.Field.name
  step with index_val as ⟨a, ha⟩
  step with index_val as ⟨b, hb⟩
  simp [WP.spec_ok, ha, hb]

theorem to_lower_spec (x : Std.U8) :
    core.num.U8.to_ascii_lowercase x ⦃ y => y.val = lower x.val ⦄ := by
  unfold core.num.U8.to_ascii_lowercase
  split
  · rename_i h
    step as ⟨y, hy⟩
    simp [lower, h, hy]
  · rename_i h
    simp [WP.spec_ok, lower, h]

theorem lowercase_list_spec (l : List Std.U8) :
    List.mapM_with_length core.num.U8.to_ascii_lowercase l ⦃ l' =>
      l'.val.map (·.val) = l.map fun x => lower x.val ⦄ := by
  induction l with
  | nil => simp [List.mapM_with_length, pure, WP.spec_ok]
  | cons a t ih =>
    simp only [List.mapM_with_length]
    apply WP.spec_bind ih
    rintro ⟨l', hl'⟩ h
    simp only
    apply WP.spec_bind (to_lower_spec a)
    intro y hy
    simp only [pure, WP.spec_ok, List.map_cons, hy]
    simp only at h
    rw [h]

theorem lowercase_spec (s : Slice Std.U8) :
    core.slice.ascii.SliceU8.make_ascii_lowercase s ⦃ s' =>
      s'.val.map (·.val) = s.val.map fun x => lower x.val ⦄ := by
  unfold core.slice.ascii.SliceU8.make_ascii_lowercase Slice.mapM
  apply WP.spec_bind (lowercase_list_spec s.val)
  rintro ⟨l', hl'⟩ h
  simp only [WP.spec_ok]
  rw [Slice.from_val]; exact h

/-- What the lowercasing loop keeps: the bytes, the names of the fields before `at` lowercased. -/
def LowerInv (fields : alloc.vec.Vec head.Field) (b0 : List Std.U8)
    (p : alloc.vec.Vec Std.U8 × Std.Usize) : Prop :=
  p.2.val ≤ fields.val.length ∧ p.1.val.length = b0.length ∧
    Lowered p.1.val b0 (fields.val.take p.2.val)

theorem lowered_step {l l0 : List Std.U8} {fs : List head.Field} {f : head.Field}
    (h : Lowered l l0 fs) (hl : l.length = l0.length) (name1 : List Std.U8)
    (h1 : f.name_start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ l.length)
    (hn : name1.map (·.val) =
      ((l.drop f.name_start.val).take (f.name_end.val - f.name_start.val)).map fun x => lower x.val)
    (hlen : name1.length = f.name_end.val - f.name_start.val) :
    Lowered (l.setSlice! f.name_start.val name1) l0 (fs ++ [f]) := by
  intro p
  rw [inName_snoc]
  by_cases hp : f.name_start.val ≤ p ∧ p < f.name_end.val
  · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨hp.1, by omega, by omega⟩]
    have hq : p - f.name_start.val < name1.length := by omega
    have e1 := congrArg (fun l => l[p - f.name_start.val]?) hn
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at e1
    rw [ite_eq_left (by omega), Nat.add_sub_cancel' hp.1] at e1
    rw [e1]
    have hlp := h p
    rcases hq0 : l0[p]? with _ | x
    · rw [hq0] at hlp; simp at hlp; omega
    · rw [hq0] at hlp
      rcases hq1 : l[p]? with _ | y
      · rw [hq1] at hlp; simp at hlp
      · rw [hq1] at hlp
        simp only [Option.map_some, Option.some.injEq] at hlp
        simp only [Option.map_some, hp, decide_true, Bool.or_true, ↓reduceIte, Option.some.injEq]
        rw [hlp]; split <;> simp [lower_lower]
  · rw [List.setSlice!_getElem?_same _ _ _ _ (by omega)]
    simp only [decide_eq_true_eq, hp, decide_false, Bool.or_false]
    exact h p

theorem response_loop_spec (fields : alloc.vec.Vec head.Field) (b0 : List Std.U8)
    (hf : ∀ f ∈ fields.val, f.name_start.val ≤ f.name_end.val ∧ f.name_end.val ≤ b0.length)
    (bytes : alloc.vec.Vec Std.U8) (at0 : Std.Usize) (h : LowerInv fields b0 (bytes, at0)) :
    head.response_loop fields bytes at0 ⦃ out => out.val.length = b0.length ∧
      Lowered out.val b0 fields.val ⦄ := by
  unfold head.response_loop
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec Std.U8 × Std.Usize) => fields.val.length - p.2.val)
    (LowerInv fields b0)
  · rintro ⟨bytes, at1⟩ ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    unfold head.response_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : at1.val < fields.val.length := by simpa [alloc.vec.Vec.len_val] using hlt
      have hget : (alloc.vec.Vec.deref fields)[at1]? = some (fields.val[at1.val]'hlt') := by
        simp [alloc.vec.Vec.deref, Slice.getElem?_Usize_eq, Slice.from_val]
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get, bind_ok, hget]
      have hfm := hf _ (List.getElem_mem hlt')
      simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
      step with field_name_spec as ⟨r, hr1, hr2⟩
      unfold core.slice.Slice.get_mut
      simp only [core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
      have hcond : r.start ≤ r.end ∧ r.end ≤ bytes.slice.length := by
        have hbl' : bytes.slice.val.length = b0.length := h1
        refine ⟨?_, ?_⟩
        · rw [UScalar.le_equiv]; omega
        · simp only [Slice.length]; omega
      rw [ite_eq_left hcond]
      simp only [bind_ok]
      step with lowercase_spec as ⟨name1, hn1⟩
      rw [Slice.from_val] at hn1
      have hfa := hfm
      rw [← hr1, ← hr2] at hfa
      have hbl : bytes.slice.val.length = b0.length := h1
      have hlen : name1.length = r.end.val - r.start.val := by
        have := congrArg List.length hn1
        simp only [List.length_map, List.slice, List.length_take, List.length_drop] at this
        simp only [Slice.length]; omega
      rw [dite_eq_left hlen]
      step as ⟨at2, hat2⟩
      simp only [WP.spec_ok, LowerInv]
      refine ⟨⟨by omega, by simp [alloc.vec.Vec.val, Slice.from_val, hbl], ?_⟩, by omega⟩
      rw [hat2, List.take_add_one, List.getElem?_eq_getElem hlt']
      simp only [Option.toList_some]
      simp only [alloc.vec.Vec.val, Slice.from_val]
      rw [hr1]
      have hne : fields.val[at1.val].name_end.val ≤ bytes.val.length := by
        have hbv : bytes.val.length = b0.length := h1
        rw [hbv]; exact hfm.2
      apply lowered_step h2 hbl name1.val hfm.1 hne
      · rw [hn1, hr1, hr2]; rfl
      · rw [← hr1, ← hr2]; exact hlen
    · rename_i hge
      have : at1.val = fields.val.length := by
        have : ¬ at1.val < fields.val.length := by simpa [alloc.vec.Vec.len_val] using hge
        omega
      simp only [WP.spec_ok]
      rw [this, List.take_length] at h2
      exact ⟨h1, h2⟩
  · exact h

/-! ## The head -/

theorem seg_lowered {L b0 : List Std.U8} {FS : List head.Field} (h : Lowered L b0 FS)
    (hlen : L.length = b0.length) (a b : Nat) (g : Bool)
    (hg : ∀ p, a ≤ p → p < b → inName FS p = g) :
    vals ((L.drop a).take (b - a)) =
      (vals ((b0.drop a).take (b - a))).map fun x => if g then lower x else x := by
  apply List.ext_getElem?
  intro q
  simp only [vals, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hq
    have := h (a + q)
    rw [this, hg (a + q) (by omega) (by omega)]
    cases b0[a + q]? <;> simp
  · simp

theorem take_seg (l : List Std.U8) (n a b : Nat) (hb : b ≤ n) :
    ((l.take n).drop a).take (b - a) = (l.drop a).take (b - a) := by
  rw [List.drop_take, List.take_take]
  congr 1; omega

/-- What `response` gives, against the specification's head `R`. -/
def ResponseOut (s : Slice Std.U8)
    (out : core.result.Result (head.ResponseHead × Std.Usize) head.Stop) (R : Except Stop Parsed) :
    Prop :=
  match out, R with
  | .Ok (h, taken), .ok P => h.minor_version.val = P.minor ∧ h.status.val = P.status ∧
      taken.val = P.used ∧ h.fieldList.map (fun p => (vals p.1, vals p.2)) = P.fields ∧
      taken.val ≤ s.length
  | .Err st, .error st' => st = stopOf st'
  | _, _ => False

theorem response_spec (s : Slice Std.U8) (hs : s.length ≤ 65536) :
    head.response s ⦃ out => ResponseOut s out (readHead (vals s.val)) ⦄ := by
  unfold head.response
  simp only [head.Field.Insts.CoreDefaultDefault.default, bind_ok]
  step with read_spec s hs as ⟨r, slots, h1⟩
  cases r with
  | Err st =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq]
    cases hR : readHead (vals s.val) with
    | ok P => rw [hR] at h1; simp [ReadOut] at h1
    | error e => rw [hR] at h1; simp only [ReadOut] at h1; simp [WP.spec_ok, ResponseOut, h1]
  | Ok x =>
    obtain ⟨m, st, taken, n⟩ := x
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases hR : readHead (vals s.val) with
    | error e => rw [hR] at h1; simp [ReadOut] at h1
    | ok P =>
      rw [hR] at h1
      simp only [ReadOut] at h1
      obtain ⟨hm, hst, htk, hn, hfs, hch, htl⟩ := h1
      simp only [lift, bind_ok]
      have hsl : (Array.to_slice slots).length = 100 := by
        simp [Array.to_slice, Slice.length, Slice.from_val]
      apply WP.spec_bind (get_to_gen (Array.to_slice slots) n)
      rintro o ⟨ho, -⟩
      obtain ⟨t, rfl, ht⟩ := ho (by omega)
      simp only [core.option.Option.unwrap_or_default, bind_ok]
      step with alloc.slice.Slice.to_vec_spec head.Field.Insts.CoreCloneClone t
        (fun x _ => rfl) as ⟨fv, hfv⟩
      apply WP.spec_bind (get_to_gen s taken)
      rintro o1 ⟨ho1, -⟩
      obtain ⟨t1, rfl, ht1⟩ := ho1 htl
      simp only [core.option.Option.unwrap_or_default, bind_ok]
      step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 t1 (fun x _ => rfl) as ⟨bv, hbv⟩
      have hfv' : fv.val = slots.val.take n.val := by
        simp only [alloc.vec.Vec.val, ← hfv, ht]; simp [Array.to_slice, Slice.from_val]
      have hbv' : bv.val = s.val.take taken.val := by simp only [alloc.vec.Vec.val, ← hbv, ht1]
      have htl' : taken.val ≤ s.val.length := htl
      have hbl : bv.val.length = taken.val := by rw [hbv']; simp; omega
      rw [← hfv'] at hch
      simp only [kept] at hfs
      rw [← hfv'] at hfs
      have hf : ∀ f ∈ fv.val,
          f.name_start.val ≤ f.name_end.val ∧ f.name_end.val ≤ bv.val.length := by
        intro f hf
        have a := chainTo_field hch f hf
        have b := chainTo_ge hch f hf
        omega
      have hinv : LowerInv fv bv.val (bv, 0#usize) := by
        refine ⟨by simp, rfl, ?_⟩
        intro p; simp [inName]
      step with response_loop_spec fv bv.val hf bv 0#usize hinv as ⟨L, hL1, hL2⟩
      simp only [WP.spec_ok, ResponseOut]
      refine ⟨hm, hst, htk, ?_, htl⟩
      rw [← hfs]
      simp only [head.ResponseHead.fieldList, List.map_map]
      apply List.map_congr_left
      intro f hf'
      have a := chainTo_field hch f hf'
      have b := chainTo_ge hch f hf'
      have hLl : L.val.length = taken.val := by rw [hL1, hbl]
      simp only [Function.comp, fieldOctets, octetsIn, fieldAt, seg]
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [Option.getD_some]
      rw [seg_lowered hL2 hL1 _ _ true, seg_lowered hL2 hL1 _ _ false]
      · rw [hbv', take_seg _ _ _ _ (by omega), take_seg _ _ _ _ (by omega)]
        simp
      · exact chainTo_value hch f hf'
      · intro p h1 h2
        simp only [inName, List.any_eq_true, decide_eq_true_eq]
        exact ⟨f, hf', h1, h2⟩

end http1.HeadProof
