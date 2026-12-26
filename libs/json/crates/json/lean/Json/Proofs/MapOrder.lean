/-
A `Map`'s order and what its operations do to it. Keys compare as their UTF-8 octets
(`map::key_order` is `bytesCmp`, `key_order_eq`); `Sorted` says entries go in strictly increasing
key order. On sorted entries whose keys fit a `usize`:

* `map::search` finds a present key's index, or an absent key's place (`search_spec`);
* `from_sorted` answers only for sorted entries, and holds them (`from_sorted_sound`);
* `insert`, when it answers no old value, puts the new entry at the key's place, in a small map
  and in a large one alike (`map_insert_sound`).
-/
module
public import Json.Proofs.ValueSpec
public import Json.Proofs.Decode
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json
open read (bind_eq_ok)

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem bytesCmp_self : ∀ a : List Std.U8, bytesCmp a a = .eq
  | [] => rfl
  | x :: a => by simp [bytesCmp, bytesCmp_self a]

theorem cmp_lt {x y : Std.U8} (h : compare x.val y.val = .lt) : x.val < y.val :=
  Nat.compare_eq_lt.mp h
theorem cmp_gt {x y : Std.U8} (h : compare x.val y.val = .gt) : y.val < x.val :=
  Nat.compare_eq_gt.mp h
theorem cmp_eq {x y : Std.U8} (h : compare x.val y.val = .eq) : x = y :=
  UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h)

theorem bytesCmp_cons (x y : Std.U8) (a b : List Std.U8) :
    bytesCmp (x :: a) (y :: b) =
      if x.val < y.val then .lt else if y.val < x.val then .gt else bytesCmp a b := by
  simp only [bytesCmp]
  rcases hc : compare x.val y.val with _ | _ | _
  · simp [cmp_lt hc]
  · have := cmp_eq hc; subst this; simp
  · have := cmp_gt hc; simp [this, Nat.not_lt.mpr (Nat.le_of_lt this)]

theorem bytesCmp_eq_iff : ∀ {a b : List Std.U8}, bytesCmp a b = .eq ↔ a = b
  | [], [] => by simp [bytesCmp]
  | [], _ :: _ => by simp [bytesCmp]
  | _ :: _, [] => by simp [bytesCmp]
  | x :: a, y :: b => by
    rw [bytesCmp_cons, List.cons.injEq]
    by_cases h1 : x.val < y.val
    · simp only [h1, ite_true, reduceCtorEq, false_iff, not_and]
      intro h; subst h; omega
    · by_cases h2 : y.val < x.val
      · simp only [h1, h2, ite_true, ite_false, reduceCtorEq, false_iff, not_and]
        intro h; subst h; omega
      · have : x = y := UScalar.eq_of_val_eq (by omega)
        subst this; simp only [h1, h2, ite_false, true_and]; exact bytesCmp_eq_iff

theorem bytesCmp_swap : ∀ a b : List Std.U8, bytesCmp b a = (bytesCmp a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    rw [bytesCmp_cons, bytesCmp_cons]
    by_cases h1 : x.val < y.val
    · simp [h1, Nat.not_lt.mpr (Nat.le_of_lt h1)]
    · by_cases h2 : y.val < x.val
      · simp [h1, h2]
      · simp only [h1, h2, ite_false]; exact bytesCmp_swap a b

theorem bytesCmp_lt_trans : ∀ {a b c : List Std.U8}, bytesCmp a b = .lt → bytesCmp b c = .lt →
    bytesCmp a c = .lt
  | [], [], _ => by simp [bytesCmp]
  | [], _ :: _, [] => by simp [bytesCmp]
  | [], _ :: _, _ :: _ => by simp [bytesCmp]
  | _ :: _, [], _ => by simp [bytesCmp]
  | _ :: _, _ :: _, [] => by simp [bytesCmp]
  | x :: a, y :: b, z :: c => by
    rw [bytesCmp_cons, bytesCmp_cons, bytesCmp_cons]
    intro h1 h2
    by_cases a1 : x.val < y.val <;> by_cases a2 : y.val < x.val <;>
      by_cases b1 : y.val < z.val <;> by_cases b2 : z.val < y.val <;>
      simp only [a1, a2, b1, b2, ite_true, ite_false, reduceCtorEq] at h1 h2 <;>
      (try omega) <;> (try (have : x.val < z.val := by omega); simp [this]) <;>
      (have e1 : x.val = y.val := by omega
       have e2 : y.val = z.val := by omega
       simp only [show ¬ x.val < z.val by omega, show ¬ z.val < x.val by omega, ite_false]
       exact bytesCmp_lt_trans h1 h2)

theorem listCmp_u8 : ∀ a b : List Std.U8, listCmp core.cmp.OrdU8 a b = ok (bytesCmp a b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    simp only [listCmp, bytesCmp, core.cmp.OrdU8, liftFun2, core.cmp.impls.OrdU8.cmp, bind_ok]
    split <;> rename_i h <;> simp [listCmp_u8 a b]

/-- The little-endian value of bytes. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt : ∀ l : List Byte, leNat l < 2 ^ (8 * l.length)
  | [] => by simp [leNat]
  | b :: l => by
    have := leNat_lt l
    have hb := b.isLt
    simp only [leNat, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, Nat.pow_add]
    have : 2 ^ 8 = 256 := rfl
    nlinarith

theorem fromLE_toNat : ∀ l : List Byte, (BitVec.fromLEBytes l).toNat = leNat l
  | [] => by simp [BitVec.fromLEBytes, leNat]
  | b :: l => by
    have ih := fromLE_toNat l
    have hl := leNat_lt l
    have hb := b.isLt
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, ih]
    simp only [leNat, List.length_cons]
    have h8 : (2:Nat) ^ 8 = 256 := rfl
    have hbig : b.toNat < 2 ^ (8 * (l.length + 1)) := by
      calc b.toNat < 2 ^ 8 := hb
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hbig]
    have hl2 : leNat l < 2 ^ (8 * (l.length + 1)) := by
      calc leNat l < 2 ^ (8 * l.length) := hl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hl2]
    have hs : leNat l <<< 8 < 2 ^ (8 * (l.length + 1)) := by
      rw [Nat.shiftLeft_eq, show 8 * (l.length + 1) = 8 * l.length + 8 by ring, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hl (by norm_num)
    rw [Nat.mod_eq_of_lt hs, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [h8]; exact hb),
      Nat.shiftLeft_eq, h8]
    ring

theorem leNat_append (l : List Byte) (x : Byte) :
    leNat (l ++ [x]) = leNat l + 256 ^ l.length * x.toNat := by
  induction l with
  | nil => simp [leNat]
  | cons b l ih => simp only [List.cons_append, leNat, ih, List.length_cons, pow_succ]; ring

/-- Big-endian bytes of one length compare as their values. -/
theorem be_compare : ∀ (a b : List Std.U8), a.length = b.length →
    compare (leNat (a.map U8.bv).reverse) (leNat (b.map U8.bv).reverse) = bytesCmp a b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.map_cons, List.reverse_cons, leNat_append, List.length_reverse, List.length_map]
    have ha := leNat_lt (a.map U8.bv).reverse
    have hb := leNat_lt (b.map U8.bv).reverse
    simp only [List.length_reverse, List.length_map] at ha hb
    rw [← h] at hb
    have ih := be_compare a b h
    have hp : (2:Nat) ^ (8 * a.length) = 256 ^ a.length := by rw [pow_mul]; rfl
    rw [hp] at ha hb
    have hx : x.bv.toNat = x.val := rfl
    have hy : y.bv.toNat = y.val := rfl
    rw [hx, hy, ← h]
    simp only [bytesCmp]
    rcases hc : compare x.val y.val with _ | _ | _
    · have hlt := Nat.compare_eq_lt.mp hc
      apply Nat.compare_eq_lt.mpr
      have : 256 ^ a.length * x.val + 256 ^ a.length ≤ 256 ^ a.length * y.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · have heq := Nat.compare_eq_eq.mp hc
      rw [heq, ← ih]
      rcases hc2 : compare (leNat (List.map U8.bv a).reverse) (leNat (List.map U8.bv b).reverse)
        with _ | _ | _
      · apply Nat.compare_eq_lt.mpr; have := Nat.compare_eq_lt.mp hc2; omega
      · apply Nat.compare_eq_eq.mpr; have := Nat.compare_eq_eq.mp hc2; omega
      · apply Nat.compare_eq_gt.mpr; have := Nat.compare_eq_gt.mp hc2; omega
    · have hgt := Nat.compare_eq_gt.mp hc
      apply Nat.compare_eq_gt.mpr
      have : 256 ^ a.length * y.val + 256 ^ a.length ≤ 256 ^ a.length * x.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgt
      omega

theorem take_cmp : ∀ (n : Nat) (a b : List Std.U8), bytesCmp (a.take n) (b.take n) ≠ .eq →
    bytesCmp (a.take n) (b.take n) = bytesCmp a b
  | 0, _, _, h => by simp [bytesCmp] at h
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, _ => rfl
  | _ + 1, _ :: _, [], _ => rfl
  | n + 1, x :: a, y :: b, h => by
    simp only [List.take_succ_cons] at h ⊢
    rw [bytesCmp_cons] at h ⊢; rw [bytesCmp_cons]
    by_cases h1 : x.val < y.val
    · simp [h1]
    · by_cases h2 : y.val < x.val
      · simp [h1, h2]
      · simp only [h1, h2, ite_false] at h ⊢; exact take_cmp n a b h

theorem cons_ne_cmp {x y : Std.U8} {a b : List Std.U8} (h : x ≠ y) :
    bytesCmp (x :: a) (y :: b) = compare x.val y.val := by
  rw [bytesCmp_cons]
  have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
  by_cases h1 : x.val < y.val
  · simp [h1, Nat.compare_eq_lt.mpr h1]
  · have h2 : y.val < x.val := by omega
    simp [h1, h2, Nat.compare_eq_gt.mpr h2]

theorem first_chunk_eq {T : Type} (s : Slice T) : core.slice.Slice.first_chunk 8#usize s =
    ok (if h : 8 ≤ s.val.length then some (Array.from (s.val.take 8) (by simp; omega)) else none) := by
  unfold core.slice.Slice.first_chunk
  split
  · rename_i h
    have h' : 8 ≤ s.val.length := by simpa using h
    simp [h']
  · rename_i h
    have h' : ¬ 8 ≤ s.val.length := by simpa using h
    simp [h']

/-- When the first octets of two byte strings differ, or one is empty, their order. -/
theorem short_order (a b : Slice Std.U8) :
    (do
      let o2 ← core.slice.Slice.first a
      let o3 ← core.slice.Slice.first b
      match o2 with
      | none => Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b
      | some x =>
        match o3 with
        | none => Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b
        | some y =>
          let b1 ← core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqU8 x y
          if b1 then ok (core.cmp.impls.OrdU8.cmp x y)
          else Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b) = ok (bytesCmp a.val b.val) := by
  simp only [core.slice.Slice.first, bind_ok, Slice.Insts.CoreCmpOrd.cmp, listCmp_u8]
  rcases ha : a.val with _ | ⟨x, a'⟩ <;> rcases hb : b.val with _ | ⟨y, b'⟩ <;> simp
  by_cases hxy : x = y
  · simp [hxy, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEqU8]
  · simp [hxy, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEqU8, cons_ne_cmp hxy]

theorem prefix_order_eq (a b : Slice Std.U8) : map.prefix_order a b = ok (bytesCmp a.val b.val) := by
  unfold map.prefix_order
  rw [first_chunk_eq, first_chunk_eq, bind_ok, bind_ok]
  by_cases ha : 8 ≤ a.val.length
  · by_cases hb : 8 ≤ b.val.length
    · simp only [ha, hb, ↓reduceDIte]
      simp only [lift, bind_ok]
      split
      · rename_i hne
        simp only [Result.ok.injEq, core.cmp.impls.OrdU64.cmp]
        have hv : ∀ s : Slice Std.U8, ∀ h : 8 ≤ s.val.length,
            (core.num.U64.from_be_bytes
              (Array.from (n := 8#usize) (s.val.take 8) (by simp; omega))).val =
                leNat ((s.val.take 8).map U8.bv).reverse := by
          intro s h
          simp only [core.num.U64.from_be_bytes, UScalar.val, Array.from_val, BitVec.fromBEBytes,
            BitVec.toNat_cast, fromLE_toNat]
        rw [hv a ha, hv b hb, be_compare _ _ (by simp; omega)]
        apply take_cmp
        intro he
        have := bytesCmp_eq_iff.mp he
        exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq (by rw [hv a ha, hv b hb, this]))
      · simp only [Slice.Insts.CoreCmpOrd.cmp, listCmp_u8]
    · simp only [ha, hb, ↓reduceDIte]; exact short_order a b
  · simp only [ha, ↓reduceDIte]
    exact short_order a b

theorem key_order_eq (a b : Str) : map.key_order a b = ok (bytesCmp a.val b.val) := by
  unfold map.key_order core.str.Str.as_bytes
  rw [bind_ok, bind_ok]
  exact prefix_order_eq a b


/-! ## The order of keys -/

/-- `a` comes before `b`, as `Ord for str` orders UTF-8 octets. -/
def BLt (a b : List Std.U8) : Prop := bytesCmp a b = .lt

theorem blt_irrefl (a : List Std.U8) : ¬ BLt a a := by simp [BLt, bytesCmp_self]

theorem blt_trans {a b c : List Std.U8} (h1 : BLt a b) (h2 : BLt b c) : BLt a c :=
  bytesCmp_lt_trans h1 h2

theorem blt_of_gt {a b : List Std.U8} (h : bytesCmp a b = .gt) : BLt b a := by
  unfold BLt; rw [bytesCmp_swap, h]; rfl

abbrev Entry := String × value.Value

/-- Entries in strictly increasing key order. -/
def Sorted (C : List Entry) : Prop := C.Pairwise (fun a b => BLt (utf8 a.1) (utf8 b.1))

/-- Every key of `C` is below `key`. -/
def Below (key : List Std.U8) (A : List Entry) : Prop := ∀ a ∈ A, BLt (utf8 a.1) key

/-- Every key of `C` is above `key`. -/
def Above (key : List Std.U8) (B : List Entry) : Prop := ∀ b ∈ B, BLt key (utf8 b.1)

/-- No key of `C` has the octets `key`. -/
def Absent (key : List Std.U8) (C : List Entry) : Prop := ∀ e ∈ C, utf8 e.1 ≠ key

/-- Every key fits a `str`. -/
def Fit (C : List Entry) : Prop := ∀ e ∈ C, (utf8 e.1).length ≤ Usize.max

/-- Whether an entry's key is below `key`. -/
def ltB (key : List Std.U8) (e : Entry) : Bool := bytesCmp (utf8 e.1) key == .lt

theorem sorted_insert {A B : List Entry} {k : String} {v : value.Value} (hs : Sorted (A ++ B))
    (ha : Below (utf8 k) A) (hb : Above (utf8 k) B) : Sorted (A ++ (k, v) :: B) := by
  unfold Sorted at *
  rw [List.pairwise_append] at hs ⊢
  obtain ⟨hA, hB, hAB⟩ := hs
  refine ⟨hA, List.pairwise_cons.mpr ⟨fun b hb' => hb b hb', hB⟩, ?_⟩
  intro a ha' b hb'
  rcases List.mem_cons.mp hb' with rfl | hb'
  · exact ha a ha'
  · exact hAB a ha' b hb'

theorem sorted_nodup {C : List Entry} (h : Sorted C) : (C.map Prod.fst).Nodup := by
  unfold Sorted at h
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp fun {a b} hab (e : a.1 = b.1) => blt_irrefl (utf8 b.1) (by rw [e] at hab; exact hab)

theorem absent_of_split {key : List Std.U8} {A B : List Entry} (ha : Below key A) (hb : Above key B) :
    Absent key (A ++ B) := by
  intro e he h
  rcases List.mem_append.mp he with he | he
  · have := ha e he; rw [h] at this; exact blt_irrefl _ this
  · have := hb e he; rw [h] at this; exact blt_irrefl _ this

/-- In sorted entries without `key`, the entries before `key`'s place and those after. -/
theorem split_sorted {key : List Std.U8} : ∀ {C : List Entry}, Sorted C → Absent key C →
    Below key (C.takeWhile (ltB key)) ∧ Above key (C.dropWhile (ltB key))
  | [], _, _ => ⟨by simp [Below], by simp [Above]⟩
  | e :: C, hs, ha => by
    have hs' : Sorted C := (List.pairwise_cons.mp hs).2
    have ha' : Absent key C := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    by_cases he : ltB key e = true
    · rw [List.takeWhile_cons_of_pos he, List.dropWhile_cons_of_pos he]
      obtain ⟨h1, h2⟩ := split_sorted hs' ha'
      refine ⟨?_, h2⟩
      intro a ha2
      rcases List.mem_cons.mp ha2 with rfl | ha2
      · simpa [ltB, BLt] using he
      · exact h1 a ha2
    · rw [List.takeWhile_cons_of_neg he, List.dropWhile_cons_of_neg he]
      refine ⟨by simp [Below], ?_⟩
      have hgt : BLt key (utf8 e.1) := by
        apply blt_of_gt
        have hne : utf8 e.1 ≠ key := ha e (List.mem_cons_self ..)
        rcases h : bytesCmp (utf8 e.1) key
        · simp [ltB, h] at he
        · exact absurd (bytesCmp_eq_iff.mp h) hne
        · rfl
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hgt
      · exact blt_trans hgt ((List.pairwise_cons.mp hs).1 b hb)

theorem takeWhile_append_drop {p : Entry → Bool} (C : List Entry) :
    C = C.takeWhile p ++ C.dropWhile p := (List.takeWhile_append_dropWhile).symm

theorem insertIdx_append_len {T : Type} (A B : List T) (x : T) :
    (A ++ B).insertIdx A.length x = A ++ x :: B := by
  induction A with
  | nil => simp [List.insertIdx_zero]
  | cons a A ih => simp [List.insertIdx_succ_cons, ih]

theorem insertIdx_append_right {T : Type} (P C : List T) (n : Nat) (x : T) :
    (P ++ C).insertIdx (P.length + n) x = P ++ C.insertIdx n x := by
  induction P with
  | nil => simp
  | cons a P ih =>
    rw [List.cons_append, List.length_cons, show P.length + 1 + n = (P.length + n) + 1 by omega,
      List.insertIdx_succ_cons, ih, List.cons_append]

/-! ## Searches -/

/-- `searchFrom` with a closure that orders each element by `c` and keeps its state. -/
theorem searchFrom_spec {T F : Type} (f : core.ops.function.FnMut F T Ordering) (c : T → Ordering)
    (g : F) : ∀ (l : List T), (∀ x ∈ l, f.call_mut g x = ok (c x, g)) → ∀ (n : Nat), searchFrom f l g n =
      ok (n + (l.takeWhile (fun x => c x == .lt)).length,
        (l.dropWhile (fun x => c x == .lt)).head?.map c == some .eq)
  | [], _, n => by simp [searchFrom]
  | x :: l, hf, n => by
    have hf' : ∀ y ∈ l, f.call_mut g y = ok (c y, g) := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have e1 : searchFrom f (x :: l) g n = (match c x with
        | .lt => searchFrom f l g (n + 1)
        | .eq => ok (n, true)
        | .gt => ok (n, false)) := by
      simp only [searchFrom, hf x (List.mem_cons_self ..), bind_ok]; rfl
    rw [e1]
    rcases hc : c x
    · rw [searchFrom_spec f c g l hf' (n + 1)]
      have : (fun x => c x == Ordering.lt) x = true := by simp [hc]
      rw [List.takeWhile_cons_of_pos (p := fun x => c x == Ordering.lt) this,
        List.dropWhile_cons_of_pos (p := fun x => c x == Ordering.lt) this]
      simp only [List.length_cons]
      congr 2; omega
    · have : ¬ (fun x => c x == Ordering.lt) x = true := by simp [hc]
      rw [List.takeWhile_cons_of_neg (p := fun x => c x == Ordering.lt) this,
        List.dropWhile_cons_of_neg (p := fun x => c x == Ordering.lt) this]
      simp [hc]
    · have : ¬ (fun x => c x == Ordering.lt) x = true := by simp [hc]
      rw [List.takeWhile_cons_of_neg (p := fun x => c x == Ordering.lt) this,
        List.dropWhile_cons_of_neg (p := fun x => c x == Ordering.lt) this]
      simp [hc]

theorem binary_search_spec {T F : Type} (f : core.ops.function.FnMut F T Ordering) (c : T → Ordering)
    (g : F) (s : Slice T) (hf : ∀ x ∈ s.val, f.call_mut g x = ok (c x, g)) :
    ∃ n : Std.Usize, n.val = (s.val.takeWhile (fun x => c x == .lt)).length ∧
      core.slice.Slice.binary_search_by f s g =
        ok (if (s.val.dropWhile (fun x => c x == .lt)).head?.map c == some .eq then .Ok n else .Err n) := by
  have hl : (s.val.takeWhile (fun x => c x == .lt)).length < 2 ^ UScalarTy.Usize.numBits := by
    have h1 := (List.takeWhile_sublist (fun x => c x == .lt) (l := s.val)).length_le
    have h2 := s.property
    have h3 : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      rw [Usize.max_def, Usize.numBits_def]
      exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    have h4 : s.val.length ≤ Usize.max := h2
    omega
  refine ⟨Usize.ofNatCore _ hl, rfl, ?_⟩
  unfold core.slice.Slice.binary_search_by
  rw [searchFrom_spec f c g s.val hf 0, bind_ok]
  simp only [Nat.zero_add]
  exact dif_pos hl

/-- With every key fitting a `str`, `deref` is the key's octets. -/
theorem deref_fit {k : String} (h : (utf8 k).length ≤ Usize.max) :
    ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref k = ok t ∧ t.val = utf8 k :=
  ⟨_, rfl, by simp [List.take_of_length_le h]⟩

theorem absent_of_search {key : List Std.U8} : ∀ {C : List Entry}, Sorted C →
    ((C.dropWhile (ltB key)).head?.map (fun e => bytesCmp (utf8 e.1) key) == some .eq) = false →
    Absent key C
  | [], _, _ => by simp [Absent]
  | e :: C, hs, h => by
    have hs' : Sorted C := (List.pairwise_cons.mp hs).2
    by_cases he : ltB key e = true
    · rw [List.dropWhile_cons_of_pos he] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro e2; simp [ltB, e2, bytesCmp_self] at he
      · exact absent_of_search hs' h x hx
    · rw [List.dropWhile_cons_of_neg he] at h
      have hgt : BLt key (utf8 e.1) := by
        apply blt_of_gt
        rcases hc : bytesCmp (utf8 e.1) key
        · simp [ltB, hc] at he
        · simp [hc] at h
        · rfl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro e2; rw [e2] at hgt; exact blt_irrefl _ hgt
      · intro e2
        have := blt_trans hgt ((List.pairwise_cons.mp hs).1 x hx)
        rw [e2] at this; exact blt_irrefl _ this

theorem present_of_search {key : List Std.U8} {C : List Entry}
    (h : ((C.dropWhile (ltB key)).head?.map (fun e => bytesCmp (utf8 e.1) key) == some .eq) = true) :
    ∃ e ∈ C, utf8 e.1 = key := by
  cases hd : (C.dropWhile (ltB key)).head? with
  | none => rw [hd] at h; simp at h
  | some e =>
    rw [hd] at h
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at h
    refine ⟨e, ?_, bytesCmp_eq_iff.mp h⟩
    exact (List.dropWhile_sublist (ltB key)).subset (List.mem_of_head? hd)

theorem below_last {key : List Std.U8} {ys : List Entry} {l : Entry} (hs : Sorted (ys ++ [l]))
    (hl : BLt (utf8 l.1) key) : Below key (ys ++ [l]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact blt_trans ((List.pairwise_append.mp hs).2.2 e he l (List.mem_singleton_self _)) hl
  · rw [List.mem_singleton.mp he]; exact hl

theorem takeWhile_all {T : Type} {p : T → Bool} : ∀ {l : List T}, (∀ x ∈ l, p x = true) →
    l.takeWhile p = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.takeWhile_cons_of_pos (h x (List.mem_cons_self ..)),
      takeWhile_all (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem search_key_none {s : Slice Entry} {key : Str} (h : s.val.getLast? = none) :
    map.search_key s key = ok (.Err 0#usize) := by
  unfold map.search_key
  simp only [core.slice.Slice.last, h, bind_ok]

theorem search_key_last {s : Slice Entry} {key : Str} {last : String} {v : value.Value}
    (h : s.val.getLast? = some (last, v)) :
    map.search_key s key = ((do
      let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref last
      let o1 ← map.key_order t key
      match o1 with
      | .lt => ok (.Err (Slice.len s))
      | .eq => do let i1 ← Slice.len s - 1#usize; ok (.Ok i1)
      | .gt => (core.slice.Slice.binary_search_by
          map.search_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering s key)) :
        Result (core.result.Result Std.Usize Std.Usize)) := by
  unfold map.search_key
  simp only [core.slice.Slice.last, h, bind_ok]
  rfl

theorem search_key_call (key : Str) (probe : String) (v : value.Value) :
    map.search_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering.call_mut key (probe, v) =
      (do
        let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref probe
        let o ← map.key_order t key
        ok (o, key)) := rfl

/-- What `search_key` answers on sorted entries: `Ok` where the key is, else `Err` of its place. -/
theorem search_key_spec {s : Slice Entry} {key : Str} (hs : Sorted s.val) (hf : Fit s.val) :
    ∃ r, map.search_key s key = ok r ∧ match r with
      | .Ok _ => ∃ e ∈ s.val, utf8 e.1 = key.val
      | .Err i => Absent key.val s.val ∧ i.val = (s.val.takeWhile (ltB key.val)).length := by
  cases hl : s.val.getLast? with
  | none =>
    have : s.val = [] := List.getLast?_eq_none_iff.mp hl
    refine ⟨_, search_key_none hl, ?_⟩
    simp [this, Absent]
  | some l =>
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    have hlm : l ∈ s.val := by rw [hys]; simp
    obtain ⟨last, v⟩ := l
    rw [search_key_last hl]
    obtain ⟨t, ht, htv⟩ := deref_fit (hf _ hlm)
    simp only [ht, bind_ok, key_order_eq, htv]
    rcases hc : bytesCmp (utf8 last) key.val
    · refine ⟨_, rfl, ?_⟩
      have hb : Below key.val s.val := by rw [hys] at hs ⊢; exact below_last hs hc
      refine ⟨fun e he e2 => by have := hb e he; rw [e2] at this; exact blt_irrefl _ this, ?_⟩
      rw [takeWhile_all (fun e he => by simpa [ltB, BLt] using hb e he)]
      simp [Slice.len]
    · obtain ⟨z, hz, hzv⟩ := scan.ok_of_spec (Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by
        have : 0 < s.val.length := List.length_pos_of_mem hlm
        simp only [Slice.len, Slice.length]; scalar_tac))
      simp only [hz, bind_ok]
      exact ⟨_, rfl, ⟨_, hlm, bytesCmp_eq_iff.mp hc⟩⟩
    · have hcl : ∀ x ∈ s.val,
          map.search_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering.call_mut key x =
            ok (bytesCmp (utf8 x.1) key.val, key) := by
        intro ⟨probe, w⟩ hx
        obtain ⟨t', ht', ht'v⟩ := deref_fit (hf _ hx)
        rw [search_key_call]
        simp only [ht', bind_ok, key_order_eq, ht'v]
      obtain ⟨n, hn, hb⟩ := binary_search_spec
        map.search_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering
        (fun x => bytesCmp (utf8 x.1) key.val) key s hcl
      refine ⟨_, hb, ?_⟩
      split
      · rename_i hfound
        split at hfound
        · exact present_of_search (by assumption)
        · cases hfound
      · rename_i i hfound
        split at hfound
        · cases hfound
        · rename_i hnf
          cases hfound
          exact ⟨absent_of_search hs (Bool.eq_false_iff.mpr hnf), hn⟩

theorem take_lt_of_found {T : Type} {p : T → Bool} {l : List T} {x : T}
    (h : (l.dropWhile p).head? = some x) : (l.takeWhile p).length < l.length := by
  have e := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  rw [List.length_append] at e
  have : 0 < (l.dropWhile p).length := by
    cases hd : l.dropWhile p with
    | nil => rw [hd] at h; cases h
    | cons _ _ => simp
  omega

theorem search_last {s : Slice Entry} {key : Str} {last : String} {v : value.Value}
    (h : s.val.getLast? = some (last, v)) :
    map.search alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd s key = ((do
      let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref last
      let o1 ← Str.Insts.CoreCmpOrd.cmp t key
      match o1 with
      | .lt => ok (.Err (Slice.len s))
      | .eq => do let i1 ← Slice.len s - 1#usize; ok (.Ok i1)
      | .gt => (core.slice.Slice.binary_search_by
          (map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering
            alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd) s key)) :
        Result (core.result.Result Std.Usize Std.Usize)) := by
  unfold map.search
  simp only [core.slice.Slice.last, h, bind_ok]
  rfl

theorem search_call (key : Str) (probe : String) (v : value.Value) :
    map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering.call_mut
      alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (probe, v) =
      (do
        let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref probe
        let o ← Str.Insts.CoreCmpOrd.cmp t key
        ok (o, key)) := rfl

/-- What `Map::insert`'s search answers on sorted entries: `Ok` inside them, else `Err` of the key's
place, the key absent. -/
theorem search_spec {s : Slice Entry} {key : Str} (hs : Sorted s.val) (hf : Fit s.val) :
    ∃ r, map.search alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd s key = ok r ∧
      match r with
      | .Ok i => i.val < s.val.length
      | .Err i => Absent key.val s.val ∧ i.val = (s.val.takeWhile (ltB key.val)).length := by
  cases hl : s.val.getLast? with
  | none =>
    have : s.val = [] := List.getLast?_eq_none_iff.mp hl
    refine ⟨.Err 0#usize, ?_, ?_⟩
    · unfold map.search; simp only [core.slice.Slice.last, hl, bind_ok]
    · simp [this, Absent]
  | some l =>
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    have hlm : l ∈ s.val := by rw [hys]; simp
    obtain ⟨last, v⟩ := l
    rw [search_last hl]
    obtain ⟨t, ht, htv⟩ := deref_fit (hf _ hlm)
    simp only [ht, bind_ok, Str.Insts.CoreCmpOrd.cmp, htv]
    rcases hc : bytesCmp (utf8 last) key.val
    · refine ⟨_, rfl, ?_⟩
      have hb : Below key.val s.val := by rw [hys] at hs ⊢; exact below_last hs hc
      refine ⟨fun e he e2 => by have := hb e he; rw [e2] at this; exact blt_irrefl _ this, ?_⟩
      rw [takeWhile_all (fun e he => by simpa [ltB, BLt] using hb e he)]
      simp [Slice.len]
    · have hpos : 0 < s.val.length := List.length_pos_of_mem hlm
      obtain ⟨z, hz, hzv⟩ := scan.ok_of_spec (Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by
        simp only [Slice.len, Slice.length]; scalar_tac))
      simp only [hz, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Slice.len] at hzv
      simp only
      scalar_tac
    · have hcl : ∀ x ∈ s.val,
          (map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering
            alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd).call_mut key x =
            ok (bytesCmp (utf8 x.1) key.val, key) := by
        intro ⟨probe, w⟩ hx
        obtain ⟨t', ht', ht'v⟩ := deref_fit (hf _ hx)
        show map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering.call_mut
          alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (probe, w) = _
        rw [search_call]
        simp only [ht', bind_ok, Str.Insts.CoreCmpOrd.cmp, ht'v]
      obtain ⟨n, hn, hb⟩ := binary_search_spec _ (fun x => bytesCmp (utf8 x.1) key.val) key s hcl
      refine ⟨_, hb, ?_⟩
      split
      · rename_i hfound
        split at hfound
        · rename_i hy
          cases hfound
          rw [hn]
          cases hd : (s.val.dropWhile (fun x => bytesCmp (utf8 x.1) key.val == .lt)).head? with
          | none => rw [hd] at hy; simp at hy
          | some x => exact take_lt_of_found hd
        · cases hfound
      · rename_i i hfound
        split at hfound
        · cases hfound
        · rename_i hnf
          cases hfound
          exact ⟨absent_of_search hs (Bool.eq_false_iff.mpr hnf), hn⟩

/-! ## A `BTreeMap`'s entries -/

/-- `btreeSplit` on `String` keys: the entries below `key`, `key`'s entry, and those after. -/
def splitL (key : List Std.U8) : List Entry → List Entry × Option Entry × List Entry
  | [] => ([], none, [])
  | (k, v) :: rest =>
    match bytesCmp (utf8 k) key with
    | .lt => ((k, v) :: (splitL key rest).1, (splitL key rest).2.1, (splitL key rest).2.2)
    | .eq => ([], some (k, v), rest)
    | .gt => ([], none, (k, v) :: rest)

theorem string_cmp (a b : String) :
    core.cmp.Ord.cmp alloc.string.String.Insts.CoreCmpOrd a b = ok (bytesCmp (utf8 a) (utf8 b)) := by
  simp [alloc.string.String.Insts.CoreCmpOrd.cmp]

theorem btreeSplit_eq (key : String) : ∀ l : List Entry,
    btreeSplit alloc.string.String.Insts.CoreCmpOrd key l = ok (splitL (utf8 key) l)
  | [] => rfl
  | (k, v) :: rest => by
    unfold btreeSplit
    rw [string_cmp, bind_ok]
    simp only [splitL]
    rcases bytesCmp (utf8 k) (utf8 key)
    · simp only [btreeSplit_eq key rest, bind_ok]; rfl
    · rfl
    · rfl

theorem splitL_none {key : List Std.U8} : ∀ {l A B : List Entry}, Sorted l →
    splitL key l = (A, none, B) → l = A ++ B ∧ Below key A ∧ Above key B
  | [], A, B, _, h => by
    simp only [splitL, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨rfl, by simp [Below], by simp [Above]⟩
  | (k, v) :: rest, A, B, hs, h => by
    simp only [splitL] at h
    rcases hc : bytesCmp (utf8 k) key
    · rw [hc] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2, rfl⟩ := h
      have hs' : Sorted rest := (List.pairwise_cons.mp hs).2
      obtain ⟨e1, e2, e3⟩ := splitL_none (A := (splitL key rest).1) (B := (splitL key rest).2.2) hs'
        (by rw [← h2])
      refine ⟨by rw [List.cons_append, ← e1], ?_, e3⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hc
      · exact e2 a ha
    · rw [hc] at h; simp at h
    · rw [hc] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨rfl, by simp [Below], ?_⟩
      have hgt := blt_of_gt hc
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hgt
      · exact blt_trans hgt ((List.pairwise_cons.mp hs).1 b hb)

theorem splitL_below {key : List Std.U8} : ∀ {l : List Entry}, Below key l → splitL key l = (l, none, [])
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have hk : bytesCmp (utf8 k) key = .lt := h _ (List.mem_cons_self ..)
    have ih := splitL_below (l := rest) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [splitL, hk, ih]

theorem splitL_absent {key : List Std.U8} : ∀ {l : List Entry}, Absent key l → (splitL key l).2.1 = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [splitL]
    rcases hc : bytesCmp (utf8 k) key
    · exact splitL_absent (fun a ha => h a (List.mem_cons_of_mem _ ha))
    · exact absurd (bytesCmp_eq_iff.mp hc) (h _ (List.mem_cons_self ..))
    · rfl

theorem insertAll_sorted : ∀ (xs acc : List Entry), Sorted (acc ++ xs) →
    btreeInsertAll (A := alloc.alloc.Global) alloc.string.String.Insts.CoreCmpOrd ⟨acc⟩ xs = ok ⟨acc ++ xs⟩
  | [], acc, _ => by simp [btreeInsertAll]
  | (k, v) :: rest, acc, hs => by
    have hb : Below (utf8 k) acc := by
      intro a ha
      exact (List.pairwise_append.mp hs).2.2 a ha (k, v) (List.mem_cons_self ..)
    unfold btreeInsertAll
    rw [btreeSplit_eq, bind_ok, splitL_below hb]
    simp only [List.append_nil]
    have := insertAll_sorted rest (acc ++ [(k, v)]) (by simpa using hs)
    simpa using this

theorem drain_vec {T : Type} : ∀ (n : Nat) (it : alloc.vec.Vec T), it.val.length < n →
    drain (core.iter.traits.iterator.IteratorVecIntoIter T) n it = ok (it.val, true)
  | 0, _, h => by omega
  | n + 1, it, h => by
    simp only [drain]
    simp only [core.iter.traits.iterator.IteratorVecIntoIter, alloc.vec.into_iter.IteratorIntoIter.next]
    split
    · rename_i heq; rw [heq, bind_ok]; rfl
    · rename_i hd tl heq
      have hl : tl.length ≤ Usize.max := by have := it.property; rw [heq] at this; simp at this; omega
      rw [bind_ok]
      show (do
        let (xs, done) ← drain (core.iter.traits.iterator.IteratorVecIntoIter T) n (alloc.vec.Vec.from tl hl)
        ok (hd :: xs, done)) = _
      rw [drain_vec n (alloc.vec.Vec.from tl hl)
        (by simp only [alloc.vec.Vec.from_val]; rw [heq] at h; simp at h; omega)]
      simp [heq]

theorem from_iter_vec {I : Type} (into : core.iter.traits.collect.IntoIterator I Entry
      (alloc.vec.into_iter.IntoIter Entry)) (x : I) (it : alloc.vec.into_iter.IntoIter Entry)
    (hx : into.into_iter x = ok it)
    (hit : into.iteratorInst = core.iter.traits.iterator.IteratorVecIntoIter Entry) (hs : Sorted it.val) :
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
      alloc.string.String.Insts.CoreCmpOrd into x = ok ⟨it.val⟩ := by
  unfold alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
  have hl : it.val.length < Usize.max + 1 := by have := it.property; omega
  rw [hx, bind_ok, hit, drain_vec (Usize.max + 1) it hl, bind_ok]
  exact insertAll_sorted it.val [] (by simpa using hs)

/-! ## `Map` -/

abbrev sortedFn := map.MapStringValue.from_sorted.closure.Insts.CoreOpsFunctionFnMutPairShared0PairStringValueShared1PairStringValueBool

theorem sorted_call (a b : Entry) :
    sortedFn.call_mut () (a, b) = (do
      let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref a.1
      let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref b.1
      let o ← map.key_order s s1
      let b1 ← core.cmp.Ordering.is_lt o
      ok (b1, ())) := rfl

theorem sorted_call_fit {a b : Entry} (ha : (utf8 a.1).length ≤ Usize.max)
    (hb : (utf8 b.1).length ≤ Usize.max) :
    sortedFn.call_mut () (a, b) = ok (bytesCmp (utf8 a.1) (utf8 b.1) == .lt, ()) := by
  obtain ⟨t, ht, htv⟩ := deref_fit ha
  obtain ⟨t', ht', ht'v⟩ := deref_fit hb
  rw [sorted_call]
  simp only [ht, ht', bind_ok, key_order_eq, htv, ht'v, core.cmp.Ordering.is_lt]

theorem sortedBy_cons2 (a b : Entry) (rest : List Entry) :
    sortedBy sortedFn (a :: b :: rest) () = (do
      let p ← sortedFn.call_mut () (a, b)
      if p.1 then sortedBy sortedFn (b :: rest) p.2 else ok false) := rfl

theorem sortedBy_sound : ∀ (l : List Entry), Fit l → sortedBy sortedFn l () = ok true → Sorted l
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: rest, hf, h => by
    rw [sortedBy_cons2, sorted_call_fit (hf a (by simp)) (hf b (by simp)), bind_ok] at h
    simp only at h
    split at h
    · rename_i hab
      have hab : BLt (utf8 a.1) (utf8 b.1) := by simpa [BLt] using hab
      have ih := sortedBy_sound (b :: rest) (fun e he => hf e (List.mem_cons_of_mem _ he)) h
      refine List.Pairwise.cons ?_ ih
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact blt_trans hab ((List.pairwise_cons.mp ih).1 c hc)
    · simp at h

/-- `from_sorted` answers only for entries in strictly increasing key order, and holds them. -/
theorem from_sorted_sound {v : alloc.vec.Vec Entry} {m : map.Map String value.Value} (hf : Fit v.val)
    (h : map.MapStringValue.from_sorted v = ok m) : Sorted v.val ∧ rfc8259.mapEntries m = v.val := by
  unfold map.MapStringValue.from_sorted at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.is_sorted_by at hb
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rw [hdv] at hb
  obtain ⟨u, hm, h2⟩ := bind_eq_ok h1
  have hbt : b = true := by
    by_contra hn
    simp [massert, hn] at hm
  subst hbt
  have hs := sortedBy_sound v.val hf hb
  refine ⟨hs, ?_⟩
  change (if alloc.vec.Vec.len v > map.SMALL_MAX then _ else _) = ok m at h2
  clear h h1
  have h := h2
  split at h
  · obtain ⟨ii, hii, h⟩ := bind_eq_ok h
    obtain ⟨bm, hbm, h⟩ := bind_eq_ok h
    unfold alloc.vec.IntoIteratorVec.into_iter at hii
    have hii' : v = ii := Eq.mp Result.ok.injEq hii
    have hs' : Sorted ii.val := by subst hii'; exact hs
    have e : core.iter.traits.iterator.Iterator.collect.default
        (core.iter.traits.iterator.IteratorVecIntoIter Entry)
        (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair
          value.Value alloc.string.String.Insts.CoreCmpOrd) ii =
        alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
          alloc.string.String.Insts.CoreCmpOrd
          (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorVecIntoIter Entry)) ii :=
      rfl
    rw [e, from_iter_vec _ ii ii rfl rfl hs'] at hbm
    simp only [Result.ok.injEq] at hbm h
    subst hbm; subst h; subst hii'
    rfl
  · simp only [Result.ok.injEq] at h
    subst h; rfl

theorem insert_at_val {T : Type} {v w : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : bounded.insert_at v i x = ok w) : w.val = v.val.insertIdx i.val x ∧ i.val ≤ v.val.length := by
  unfold bounded.insert_at at h
  split at h
  · rename_i hi
    split at h
    · simp only [Result.ok.injEq] at h
      subst h
      exact ⟨by simp, hi⟩
    · simp at h
  · simp at h

theorem not_ltB_of_above {key : List Std.U8} {b : Entry} (h : BLt key (utf8 b.1)) : ltB key b = false := by
  unfold ltB
  rw [bytesCmp_swap, show bytesCmp key (utf8 b.1) = .lt from h]
  rfl

theorem split_unique {key : List Std.U8} : ∀ {A B : List Entry}, Below key A → Above key B →
    (A ++ B).takeWhile (ltB key) = A ∧ (A ++ B).dropWhile (ltB key) = B
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], b :: B, _, hB => by
    have := not_ltB_of_above (hB b (List.mem_cons_self ..))
    simp [this]
  | a :: A, B, hA, hB => by
    have ha : ltB key a = true := by simpa [ltB, BLt] using hA a (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := split_unique (A := A) (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hB
    rw [List.cons_append, List.takeWhile_cons_of_pos ha, List.dropWhile_cons_of_pos ha, h1, h2]
    exact ⟨rfl, rfl⟩

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := Eq.mp Result.ok.injEq h

theorem lift_ok {α : Type} {a b : α} (h : lift a = ok b) : a = b := ok_inj h

/-- `insert_new` on a small map at the place of an absent key: the key goes in at its place. -/
theorem insert_new_small {entries : alloc.vec.Vec Entry} {index : Std.Usize} {key : String}
    {item v : value.Value} {back : value.Value → map.Repr String value.Value}
    (hs : Sorted entries.val) (habs : Absent (utf8 key) entries.val)
    (hidx : index.val = (entries.val.takeWhile (ltB (utf8 key))).length)
    (h : map.insert_new (.Small entries) index key item = ok (v, back)) :
    rfc8259.mapEntries ⟨back v⟩ = entries.val.takeWhile (ltB (utf8 key)) ++ (key, item) ::
      entries.val.dropWhile (ltB (utf8 key)) := by
  obtain ⟨hA, hB⟩ := split_sorted hs habs
  unfold map.insert_new at h
  change Std.bind (if alloc.vec.Vec.len entries >= map.SMALL_MAX then _ else _) _ = _ at h
  obtain ⟨repr1, hr1, h⟩ := bind_eq_ok h
  split at hr1
  · -- Past `SMALL_MAX` entries, the map becomes a `BTreeMap` first.
    obtain ⟨⟨e1, e2⟩, ht, hr1⟩ := bind_eq_ok hr1
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at ht
    have ht := ok_inj ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, -⟩ := ht
    obtain ⟨bm, hbm, hr1⟩ := bind_eq_ok hr1
    rw [from_iter_vec _ entries entries rfl rfl hs] at hbm
    have hbm := ok_inj hbm
    subst hbm
    have hr1 := ok_inj hr1
    subst hr1
    change Std.bind (alloc.collections.btree.map.BTreeMap.entry _ _ _ key) _ = _ at h
    obtain ⟨⟨en, eb⟩, he, h⟩ := bind_eq_ok h
    unfold alloc.collections.btree.map.BTreeMap.entry at he
    have hnone := splitL_absent (key := utf8 key) habs
    rcases hsp : splitL (utf8 key) entries.val with ⟨A, F, B⟩
    rw [hsp] at hnone
    simp only at hnone
    subst hnone
    obtain ⟨hAB, hA', hB'⟩ := splitL_none hs hsp
    rw [btreeSplit_eq, bind_ok] at he
    change (match splitL (utf8 key) entries.val with | (a, b, c) => _) = _ at he
    rw [hsp] at he
    change ok (_, _) = _ at he
    have he := ok_inj he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    change Std.bind (alloc.collections.btree.map.entry.Entry.or_insert _ _ _ item) _ = _ at h
    obtain ⟨⟨v', ob⟩, ho, h⟩ := bind_eq_ok h
    simp only [alloc.collections.btree.map.entry.Entry.or_insert] at ho
    have ho := ok_inj ho
    simp only [Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    change ok (_, _) = _ at h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := split_unique hA' hB'
    rw [← hAB] at e1 e2
    rw [e1, e2]
    rfl
  · have hr1 := ok_inj hr1
    subst hr1
    change Std.bind (massert _) _ = _ at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    change Std.bind (bounded.insert_at entries index (key, item)) _ = _ at h
    obtain ⟨entries1, hia, h⟩ := bind_eq_ok h
    obtain ⟨hval, hle⟩ := insert_at_val hia
    change Std.bind (lift (alloc.vec.Vec.deref_mut entries1)) _ = _ at h
    obtain ⟨⟨sl, dmb⟩, hdm, h⟩ := bind_eq_ok h
    have hdm := lift_ok hdm
    simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at hdm
    obtain ⟨rfl, rfl⟩ := hdm
    change Std.bind (map.at_mut entries1.slice index) _ = _ at h
    obtain ⟨⟨⟨k1, v1⟩, amb⟩, ham, h⟩ := bind_eq_ok h
    have hlt : index.val < entries1.val.length := by
      rw [hval, List.length_insertIdx_of_le_length hle]; omega
    unfold map.at_mut Slice.index_mut_usize at ham
    obtain ⟨x, hx, ham⟩ := bind_eq_ok ham
    unfold Slice.index_usize at hx
    have hget : entries1.slice[index]? = some (entries1.val[index.val]) := by
      simp [alloc.vec.Vec.val] at hlt ⊢
    rw [hget] at hx
    have hx := ok_inj hx
    subst hx
    have ham := ok_inj ham
    simp only [Prod.mk.injEq] at ham
    obtain ⟨hkv, rfl⟩ := ham
    change ok (_, _) = _ at h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 : (Slice.set entries1.slice index (k1, v1)).val = entries1.val.set index.val (k1, v1) := by
      simp [Slice.set, Slice.setAtNat, alloc.vec.Vec.val]
    show (Slice.set entries1.slice index (k1, v1)).val = _
    rw [e1, ← hkv, List.set_getElem_self, hval, hidx]
    have := insertIdx_append_len (entries.val.takeWhile (ltB (utf8 key)))
      (entries.val.dropWhile (ltB (utf8 key))) (key, item)
    rw [← takeWhile_append_drop] at this
    exact this

theorem map_insert_sound {m m' : map.Map String value.Value} {key : String} {item : value.Value}
    (hs : Sorted (rfc8259.mapEntries m)) (hf : Fit (rfc8259.mapEntries m))
    (hk : (utf8 key).length ≤ Usize.max)
    (h : map.MapStringValue.insert m key item = ok (none, m')) :
    ∃ A B, rfc8259.mapEntries m = A ++ B ∧ Below (utf8 key) A ∧ Above (utf8 key) B ∧
      rfc8259.mapEntries m' = A ++ (key, item) :: B := by
  obtain ⟨repr⟩ := m
  cases repr with
  | Small entries =>
    unfold map.MapStringValue.insert at h
    change Std.bind (alloc.string.String.as_str key) _ = _ at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, htv⟩ := deref_fit hk
    have hs1' : s1 = t := by
      have := hs1.symm.trans ht
      exact ok_inj this
    subst hs1'
    have hs' : Sorted entries.val := hs
    have hf' : Fit entries.val := hf
    have hsv : (alloc.vec.Vec.deref entries).val = entries.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨r, hr, hrs⟩ := search_spec (s := alloc.vec.Vec.deref entries) (key := s1)
      (by rw [hsv]; exact hs') (by rw [hsv]; exact hf')
    obtain ⟨r', hr', h⟩ := bind_eq_ok h
    rw [hr] at hr'
    have := ok_inj hr'
    subst this
    cases r with
    | Ok index =>
      exfalso
      change Std.bind (lift (alloc.vec.Vec.deref_mut entries)) _ = _ at h
      obtain ⟨⟨s2, dmb⟩, hd, h⟩ := bind_eq_ok h
      have hd := lift_ok hd
      simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      change Std.bind (core.slice.Slice.get_mut _ entries.slice index) _ = _ at h
      obtain ⟨⟨o, gmb⟩, hg, h⟩ := bind_eq_ok h
      simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get_mut] at hg
      have hg := ok_inj hg
      simp only [Prod.mk.injEq] at hg
      obtain ⟨ho, -⟩ := hg
      have hlt : index.val < entries.val.length := by rw [← hsv]; exact hrs
      have hget : entries.slice[index]? = some (entries.val[index.val]) := by
        simp [alloc.vec.Vec.val] at hlt ⊢
      rw [hget] at ho
      subst ho
      change ok (some _, _) = _ at h
      have h := ok_inj h
      simp at h
    | Err index =>
      change Std.bind (map.insert_new (.Small entries) index key item) _ = _ at h
      obtain ⟨⟨v, back⟩, hin, h⟩ := bind_eq_ok h
      change ok (_, _) = _ at h
      have h := ok_inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨habs, hidx⟩ := hrs
      rw [htv] at habs hidx
      rw [hsv] at habs hidx
      obtain ⟨hA, hB⟩ := split_sorted hs' habs
      refine ⟨_, _, (takeWhile_append_drop entries.val), hA, hB, insert_new_small hs' habs hidx hin⟩
  | Large large =>
    unfold map.MapStringValue.insert at h
    change Std.bind (alloc.collections.btree.map.BTreeMap.insert _ _ large key item) _ = _ at h
    obtain ⟨⟨o, large1⟩, hi, h⟩ := bind_eq_ok h
    change ok (_, _) = _ at h
    have h := ok_inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold alloc.collections.btree.map.BTreeMap.insert at hi
    rw [btreeSplit_eq, bind_ok] at hi
    rcases hsp : splitL (utf8 key) large.entries with ⟨A, F, B⟩
    change (match splitL (utf8 key) large.entries with | (a, b, c) => _) = _ at hi
    rw [hsp] at hi
    cases F with
    | some kv =>
      obtain ⟨k0, old⟩ := kv
      change ok (_, _) = _ at hi
      have hi := ok_inj hi
      simp at hi
    | none =>
      change ok (_, _) = _ at hi
      have hi := ok_inj hi
      simp only [Prod.mk.injEq] at hi
      obtain ⟨-, rfl⟩ := hi
      obtain ⟨hAB, hA, hB⟩ := splitL_none (l := large.entries) hs hsp
      exact ⟨A, B, hAB, hA, hB, rfl⟩

end json
