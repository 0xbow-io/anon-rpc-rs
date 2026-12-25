/-
A router status entry's `w` item (`src/dir/args.rs`, `src/dir/consensus.rs`) against
`Spec.Netdoc` (dir-spec item `w`): `search` is a binary search of entries sorted by key,
`put_entry` keeps them sorted with the last value of each key, `param_values` reads
`pairsRead (splitSp ..)`, and `weight` is `weightOf`. Partial correctness (`OkSpec`), as for the
rest of the lexer.
-/
import AnonRpcTor.Proofs.DirRouter
import AnonRpcTor.Proofs.DirSplit
import AnonRpcTor.Spec.DirWeight

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## The byte order -/

theorem bytesCmp_self : ∀ a : List Std.U8, anon_rpc_tor.bytesCmp a a = .eq
  | [] => rfl
  | x :: xs => by simp [anon_rpc_tor.bytesCmp, bytesCmp_self xs]

theorem bytesCmp_eq : ∀ {a b : List Std.U8}, anon_rpc_tor.bytesCmp a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [anon_rpc_tor.bytesCmp] at h
  | _ :: _, [], h => by simp [anon_rpc_tor.bytesCmp] at h
  | x :: xs, y :: ys, h => by
    simp only [anon_rpc_tor.bytesCmp] at h
    by_cases h1 : x.val < y.val
    · simp [h1] at h
    · by_cases h2 : y.val < x.val
      · simp [h1, h2] at h
      · simp only [h1, h2, ite_false] at h
        have hx : x = y := UScalar.eq_of_val_eq (by omega)
        rw [hx, bytesCmp_eq h]

theorem bytesCmp_swap : ∀ (a b : List Std.U8),
    anon_rpc_tor.bytesCmp a b = .lt ↔ anon_rpc_tor.bytesCmp b a = .gt
  | [], [] => by simp [anon_rpc_tor.bytesCmp]
  | [], _ :: _ => by simp [anon_rpc_tor.bytesCmp]
  | _ :: _, [] => by simp [anon_rpc_tor.bytesCmp]
  | x :: xs, y :: ys => by
    simp only [anon_rpc_tor.bytesCmp]
    by_cases h1 : x.val < y.val
    · have : ¬ y.val < x.val := by omega
      simp [h1, this]
    · by_cases h2 : y.val < x.val
      · simp [h1, h2]
      · simp only [h1, h2, ite_false]; exact bytesCmp_swap xs ys

theorem bytesCmp_trans : ∀ {a b c : List Std.U8}, anon_rpc_tor.bytesCmp a b = .lt →
    anon_rpc_tor.bytesCmp b c = .lt → anon_rpc_tor.bytesCmp a c = .lt := by
  intro hab hbc
  rw [bytesCmp_lt] at hab hbc ⊢
  exact lexLt_trans hab hbc
where
  lexLt_trans : ∀ {a b c : List Nat}, lexLt a b = true → lexLt b c = true → lexLt a c = true
    | [], [], _, h, _ => by simp [lexLt] at h
    | _ :: _, [], _, h, _ => by simp [lexLt] at h
    | [], _ :: _, [], _, h => by simp [lexLt] at h
    | [], _ :: _, _ :: _, _, _ => rfl
    | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h
    | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [lexLt] at h1 h2 ⊢
      by_cases a1 : x < y
      · by_cases b1 : y < z
        · have : x < z := by omega
          simp [this]
        · by_cases b2 : z < y
          · simp [b1, b2] at h2
          · have : x < z := by omega
            simp [this]
      · by_cases a2 : y < x
        · simp [a1, a2] at h1
        · have hxy : x = y := by omega
          subst hxy
          simp only [a1, ite_false] at h1
          by_cases b1 : x < z
          · simp [b1]
          · by_cases b2 : z < x
            · simp [b1, b2] at h2
            · simp only [b1, b2, ite_false] at h2 ⊢
              exact lexLt_trans h1 h2

/-! ## Sorted entries -/

/-- The key of entry `j`: the bytes of its range of `text`. -/
def keyAt {T : Type} (text : Str) (es : List (dir.args.Entry T)) (j : Nat) : List Std.U8 :=
  match es[j]? with
  | some e => (strRange text e.start.val e.end.val).val
  | none => []

/-- Every entry's range is a range of `text`. -/
def KeysOk {T : Type} (text : Str) (es : List (dir.args.Entry T)) : Prop :=
  ∀ e ∈ es, rangeOk text e.start.val e.end.val = true

/-- The keys are in strictly increasing byte order. -/
def SortedKeys {T : Type} (text : Str) (es : List (dir.args.Entry T)) : Prop :=
  ∀ i j, i < j → j < es.length → anon_rpc_tor.bytesCmp (keyAt text es i) (keyAt text es j) = .lt

theorem compare_key_eq {T : Type} (text : Str) (es : Slice (dir.args.Entry T)) (idx : Std.Usize)
    (nm : Str) (hk : KeysOk text es.val) (hi : idx.val < es.val.length) :
    dir.args.compare_key text es idx nm =
      ok (anon_rpc_tor.bytesCmp (keyAt text es.val idx.val) nm.val) := by
  unfold dir.args.compare_key keyAt
  have he : es.val[idx.val]? = some es.val[idx.val] := List.getElem?_eq_getElem hi
  have hr := hk _ (List.getElem_mem hi)
  simp only [slice_get_usize, he, bind_ok, core.str.Str.get,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hr, ite_true,
    Str.Insts.CoreCmpOrd.cmp]

/-- What `search` returns on sorted entries: the index of `nm`'s entry, or else the index
where it would go, every key before it below `nm` and every key from it on above. -/
def SearchPost {T : Type} (text : Str) (es : List (dir.args.Entry T)) (nm : Str)
    (x : Bool × Std.Usize) : Prop :=
  (x.1 = true → x.2.val < es.length ∧ keyAt text es x.2.val = nm.val) ∧
  (x.1 = false → x.2.val ≤ es.length ∧
    (∀ j, j < x.2.val → anon_rpc_tor.bytesCmp (keyAt text es j) nm.val = .lt) ∧
    (∀ j, x.2.val ≤ j → j < es.length → anon_rpc_tor.bytesCmp (keyAt text es j) nm.val = .gt))

theorem search_ok {T : Type} (text : Str) (es : Slice (dir.args.Entry T)) (nm : Str)
    (hk : KeysOk text es.val) (hs : SortedKeys text es.val) (x : Bool × Std.Usize)
    (h : dir.args.search text es nm = ok x) : SearchPost text es.val nm x := by
  unfold dir.args.search dir.args.search_loop at h
  refine loop_partial
    (fun (y : Std.Usize × Std.Usize × Bool) => y.1.val ≤ y.2.1.val ∧ y.2.1.val ≤ es.val.length ∧
      (∀ j, j < y.1.val → anon_rpc_tor.bytesCmp (keyAt text es.val j) nm.val = .lt) ∧
      (∀ j, y.2.1.val ≤ j → j < es.val.length →
        anon_rpc_tor.bytesCmp (keyAt text es.val j) nm.val = .gt) ∧
      (y.2.2 = true → y.1.val < es.val.length ∧ keyAt text es.val y.1.val = nm.val))
    (SearchPost text es.val nm) _ ?_ _ ⟨(by simp), (by simp [Slice.len_val]), (by simp),
      (fun j hj hj' => by simp [Slice.len_val] at hj; omega), (by simp)⟩ _ h
  rintro ⟨lo, hi, fd⟩ ⟨h1, h2, h3, h4, h5⟩ r hr
  dsimp only at h1 h2 h3 h4 h5
  unfold dir.args.search_loop.body at hr
  cases fd with
  | true =>
    simp at hr; subst hr
    obtain ⟨h5a, h5b⟩ := h5 rfl
    exact ⟨fun _ => ⟨h5a, h5b⟩, fun h => by cases h⟩
  | false =>
  simp only [Bool.false_eq_true, ite_false] at hr
  by_cases hlt : lo < hi
  · rw [if_pos hlt] at hr
    have hlt' : lo.val < hi.val := hlt
    obtain ⟨i, hi_, hr⟩ := bind_eq_ok hr
    have hiv : i.val = hi.val - lo.val := by
      have := post_of_eq (Usize.sub_spec (x := hi) (y := lo) (by omega)) hi_; exact this.1
    obtain ⟨i1, hi1, hr⟩ := bind_eq_ok hr
    have hi1v : i1.val = i.val / 2 := by
      have := post_of_eq (Usize.div_spec i (y := 2#usize) (by decide)) hi1; simpa using this
    obtain ⟨m, hm, hr⟩ := bind_eq_ok hr
    have hmv : m.val = lo.val + i1.val := by
      have := post_of_eq (Usize.add_spec (x := lo) (y := i1) (by scalar_tac)) hm; simpa using this
    have hm1 : m.val < hi.val := by omega
    have hm0 : lo.val ≤ m.val := by omega
    have hmlen : m.val < es.val.length := by omega
    rw [compare_key_eq text es m nm hk hmlen, bind_ok] at hr
    cases ho : anon_rpc_tor.bytesCmp (keyAt text es.val m.val) nm.val with
    | lt =>
      rw [ho] at hr
      obtain ⟨lo1, hlo1, hr⟩ := bind_eq_ok hr
      have hlo1v : lo1.val = m.val + 1 := by
        have := post_of_eq (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac)) hlo1; simpa using this
      simp only [ok.injEq] at hr; subst hr
      dsimp only
      refine ⟨by omega, h2, fun j hj => ?_, h4, fun h => by cases h⟩
      by_cases hjm : j = m.val
      · rw [hjm]; exact ho
      · exact bytesCmp_trans (hs j m.val (by omega) hmlen) ho
    | eq =>
      rw [ho] at hr
      simp only [ok.injEq] at hr; subst hr
      have hkey := bytesCmp_eq ho
      dsimp only
      refine ⟨by omega, h2, fun j hj => ?_, h4, fun _ => ⟨hmlen, hkey⟩⟩
      have := hs j m.val hj hmlen
      rw [hkey] at this; exact this
    | gt =>
      rw [ho] at hr
      simp only [ok.injEq] at hr; subst hr
      dsimp only
      refine ⟨hm0, by omega, h3, fun j hj hj' => ?_, fun h => by cases h⟩
      by_cases hjm : j = m.val
      · rw [hjm]; exact ho
      · exact (bytesCmp_swap _ _).mp
          (bytesCmp_trans ((bytesCmp_swap _ _).mpr ho) (hs m.val j (by omega) hj'))
  · rw [if_neg hlt] at hr
    simp only [ok.injEq] at hr; subst hr
    have : hi.val ≤ lo.val := by have := hlt; simp only [UScalar.lt_equiv] at this; omega
    unfold SearchPost; dsimp only
    refine ⟨fun h => (by cases h), fun _ => ⟨(by omega), h3, fun j hj hj' => h4 j (by omega) hj'⟩⟩

/-! ## The map of pairs -/

theorem lookupLast_snoc (acc : List (List Nat × Nat)) (kv : List Nat × Nat) (k : List Nat) :
    lookupLast (acc ++ [kv]) k = if kv.1 = k then some kv.2 else lookupLast acc k := by
  by_cases h : kv.1 = k
  · simp [lookupLast, h]
  · simp [lookupLast, h]

theorem keysOf_snoc (acc : List (List Nat × Nat)) (kv : List Nat × Nat) :
    keysOf (acc ++ [kv]) = if kv.1 ∈ keysOf acc then keysOf acc else keysOf acc ++ [kv.1] := by
  unfold keysOf; rw [List.foldl_append]; rfl

theorem mem_keysOf (acc : List (List Nat × Nat)) (k : List Nat) :
    k ∈ keysOf acc ↔ lookupLast acc k ≠ none := by
  induction acc using List.reverseRecOn with
  | nil => simp [keysOf, lookupLast]
  | append_singleton acc kv ih =>
    rw [keysOf_snoc, lookupLast_snoc]
    by_cases hk : kv.1 = k
    · subst hk
      by_cases hm : kv.1 ∈ keysOf acc <;> simp [hm]
    · by_cases hm : kv.1 ∈ keysOf acc
      · simp only [hm, ite_true, hk, ite_false]; exact ih
      · simp only [hm, ite_false, hk, List.mem_append, List.mem_singleton]
        rw [← ih]; constructor
        · rintro (h | h); exact h; exact absurd h.symm hk
        · exact Or.inl

/-- The value of entry `j`. -/
def valAt (es : List (dir.args.Entry Std.U32)) (j : Nat) : Nat :=
  match es[j]? with
  | some e => e.value.val
  | none => 0

/-- Entries `es` of `text` hold the pairs `acc`: their ranges are ranges of `text`, their keys
strictly increase, each holds the last value of its key, every key of `acc` has one, and there
is one per distinct key. -/
def PairsRep (text : Str) (es : List (dir.args.Entry Std.U32)) (acc : List (List Nat × Nat)) :
    Prop :=
  KeysOk text es ∧ SortedKeys text es ∧
  (∀ j, j < es.length → lookupLast acc (nats (keyAt text es j)) = some (valAt es j)) ∧
  (∀ k ∈ keysOf acc, ∃ j, j < es.length ∧ nats (keyAt text es j) = k) ∧
  es.length = (keysOf acc).length

theorem keyAt_getElem {T : Type} (text : Str) (es : List (dir.args.Entry T)) (j : Nat)
    (hj : j < es.length) :
    keyAt text es j = (strRange text es[j].start.val es[j].end.val).val := by
  simp [keyAt, List.getElem?_eq_getElem hj]

/-- `Pairs::get` is the last value of the key. -/
theorem pairs_get_ok (p : dir.args.Pairs Std.U32) (acc : List (List Nat × Nat))
    (hr : PairsRep p.text p.entries.val acc) (nm : Str) (o : Option Std.U32)
    (h : dir.args.Pairs.get core.marker.CopyU32 p nm = ok o) :
    o.map (·.val) = lookupLast acc (nats nm.val) := by
  obtain ⟨hk, hs, hv, hkeys, -⟩ := hr
  unfold dir.args.Pairs.get at h
  obtain ⟨⟨b, idx⟩, hse, h⟩ := bind_eq_ok h
  have hk' : KeysOk p.text (alloc.vec.Vec.deref p.entries).val := by rw [deref_val]; exact hk
  have hs' : SortedKeys p.text (alloc.vec.Vec.deref p.entries).val := by rw [deref_val]; exact hs
  obtain ⟨ht, hf⟩ := search_ok _ _ _ hk' hs' _ hse
  rw [deref_val] at ht hf
  cases b with
  | true =>
    obtain ⟨hlt, hkey⟩ := ht rfl
    dsimp only at hlt hkey
    change (if true = true then _ else _) = ok o at h
    rw [if_pos rfl] at h
    dsimp only at h
    rw [slice_get_usize, deref_val, List.getElem?_eq_getElem hlt, bind_ok] at h
    have h' : o = some p.entries.val[idx.val].value := by simpa using h.symm
    subst h'
    rw [← hkey, hv idx.val hlt]; simp [valAt, List.getElem?_eq_getElem hlt]
  | false =>
    change (if false = true then _ else _) = ok o at h
    rw [if_neg (by decide)] at h
    have h' : o = none := by simpa using h.symm
    subst h'
    obtain ⟨hle, hlo, hhi⟩ := hf rfl
    dsimp only at hle hlo hhi
    symm
    by_contra hne
    obtain ⟨j, hj, hjk⟩ := hkeys _ ((mem_keysOf _ _).mpr hne)
    have he : keyAt p.text p.entries.val j = nm.val := nats_inj.mp hjk
    by_cases hji : j < idx.val
    · have := hlo j hji; rw [he, bytesCmp_self] at this; cases this
    · have := hhi j (by omega) hj; rw [he, bytesCmp_self] at this; cases this

theorem keys_ne {T : Type} {text : Str} {es : List (dir.args.Entry T)} (hs : SortedKeys text es)
    {i j : Nat} (hi : i < es.length) (hj : j < es.length) (hne : i ≠ j) :
    nats (keyAt text es i) ≠ nats (keyAt text es j) := by
  intro h
  have h' := nats_inj.mp h
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := hs i j hl hj; rw [h', bytesCmp_self] at this; cases this
  · have := hs j i hl hi; rw [h', bytesCmp_self] at this; cases this

theorem eraseIdx_insertIdx {α : Type} : ∀ (l : List α) (i : Nat) (x : α), i < l.length →
    (l.eraseIdx i).insertIdx i x = l.set i x
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | y :: l, i + 1, x, h => by
    simp only [List.eraseIdx_cons_succ, List.set_cons_succ]
    rw [List.insertIdx_succ_cons, eraseIdx_insertIdx l i x (by simpa using h)]

/-- Replacing the entry of a key keeps the map, with the key's new value. -/
theorem rep_set (text : Str) (es : List (dir.args.Entry Std.U32)) (acc : List (List Nat × Nat))
    (e : dir.args.Entry Std.U32) (i : Nat) (hr : PairsRep text es acc)
    (he : rangeOk text e.start.val e.end.val = true) (hi : i < es.length)
    (hkey : keyAt text es i = (strRange text e.start.val e.end.val).val) :
    PairsRep text (es.set i e) (acc ++ [(nats (strRange text e.start.val e.end.val).val, e.value.val)]) := by
  obtain ⟨hk, hs, hv, hkeys, hlen⟩ := hr
  have hka : ∀ j, keyAt text (es.set i e) j = keyAt text es j := by
    intro j
    by_cases hij : i = j
    · subst hij
      rw [hkey]; simp [keyAt, List.getElem?_set_self hi]
    · simp [keyAt, List.getElem?_set_ne hij]
  have hva : ∀ j, j ≠ i → valAt (es.set i e) j = valAt es j := by
    intro j hj; simp [valAt, List.getElem?_set_ne (Ne.symm hj)]
  have hmem : nats (strRange text e.start.val e.end.val).val ∈ keysOf acc := by
    rw [mem_keysOf, ← hkey, hv i hi]; simp
  refine ⟨fun x hx => ?_, fun a b hab hb => ?_, fun j hj => ?_, fun k hk' => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact hk x hx
    · rw [hx]; exact he
  · rw [hka, hka]; exact hs a b hab (by simpa using hb)
  · rw [List.length_set] at hj
    rw [hka, lookupLast_snoc]
    by_cases hji : j = i
    · subst hji
      rw [hkey]; simp [valAt, List.getElem?_set_self hi]
    · have hne : nats (strRange text e.start.val e.end.val).val ≠ nats (keyAt text es j) := by
        rw [← hkey]; exact keys_ne hs hi hj (Ne.symm hji)
      simp only [hne, ite_false]; rw [hva j hji]; exact hv j hj
  · rw [keysOf_snoc, if_pos hmem] at hk'
    obtain ⟨j, hj, hjk⟩ := hkeys k hk'
    exact ⟨j, by simpa using hj, by rw [hka]; exact hjk⟩
  · rw [List.length_set, keysOf_snoc, if_pos hmem]; exact hlen

/-- Inserting the entry of a new key where `search` found its place keeps the map, with the key
added. -/
theorem rep_insert (text : Str) (es : List (dir.args.Entry Std.U32)) (acc : List (List Nat × Nat))
    (e : dir.args.Entry Std.U32) (i : Nat) (hr : PairsRep text es acc)
    (he : rangeOk text e.start.val e.end.val = true) (hi : i ≤ es.length)
    (hlo : ∀ j, j < i → anon_rpc_tor.bytesCmp (keyAt text es j)
      (strRange text e.start.val e.end.val).val = .lt)
    (hhi : ∀ j, i ≤ j → j < es.length → anon_rpc_tor.bytesCmp (keyAt text es j)
      (strRange text e.start.val e.end.val).val = .gt) :
    PairsRep text (es.insertIdx i e)
      (acc ++ [(nats (strRange text e.start.val e.end.val).val, e.value.val)]) := by
  obtain ⟨hk, hs, hv, hkeys, hlen⟩ := hr
  generalize hK : (strRange text e.start.val e.end.val).val = K at hlo hhi ⊢
  have hka : ∀ j, keyAt text (es.insertIdx i e) j =
      if j < i then keyAt text es j else if j = i then K else keyAt text es (j - 1) := by
    intro j
    simp only [keyAt, List.getElem?_insertIdx]
    by_cases h1 : j < i
    · simp [h1]
    · by_cases h2 : j = i
      · subst h2; simp [hi, hK]
      · simp [h1, h2]
  have hva : ∀ j, valAt (es.insertIdx i e) j =
      if j < i then valAt es j else if j = i then e.value.val else valAt es (j - 1) := by
    intro j
    simp only [valAt, List.getElem?_insertIdx]
    by_cases h1 : j < i
    · simp [h1]
    · by_cases h2 : j = i
      · subst h2; simp [hi]
      · simp [h1, h2]
  have hnew : ∀ j, j < es.length → nats (keyAt text es j) ≠ nats K := by
    intro j hj hc
    have := nats_inj.mp hc
    by_cases hji : j < i
    · have h' := hlo j hji; rw [this, bytesCmp_self] at h'; cases h'
    · have h' := hhi j (by omega) hj; rw [this, bytesCmp_self] at h'; cases h'
  have hmem : nats K ∉ keysOf acc := by
    intro hm
    obtain ⟨j, hj, hjk⟩ := hkeys _ hm
    exact hnew j hj hjk
  have hlen' : (es.insertIdx i e).length = es.length + 1 := List.length_insertIdx_of_le_length hi e
  refine ⟨fun x hx => ?_, fun a b hab hb => ?_, fun j hj => ?_, fun k hk' => ?_, ?_⟩
  · rcases (List.mem_insertIdx hi).mp hx with hx | hx
    · rw [hx]; exact he
    · exact hk x hx
  · rw [hlen'] at hb
    rw [hka, hka]
    by_cases ha1 : a < i
    · by_cases hb1 : b < i
      · simp only [ha1, hb1, ite_true]; exact hs a b hab (by omega)
      · by_cases hb2 : b = i
        · subst hb2; simp only [ha1, Nat.lt_irrefl, ite_true, ite_false]; exact hlo a ha1
        · simp only [ha1, hb1, hb2, ite_true, ite_false]
          exact bytesCmp_trans (hlo a ha1) ((bytesCmp_swap _ _).mpr (hhi (b - 1) (by omega) (by omega)))
    · by_cases ha2 : a = i
      · have hb1 : ¬ b < i := by omega
        have hb2 : ¬ b = i := by omega
        subst ha2
        simp only [Nat.lt_irrefl, hb1, hb2, ite_true, ite_false]
        exact (bytesCmp_swap _ _).mpr (hhi (b - 1) (by omega) (by omega))
      · have hb1 : ¬ b < i := by omega
        have hb2 : ¬ b = i := by omega
        simp only [ha1, ha2, hb1, hb2, ite_false]
        exact hs (a - 1) (b - 1) (by omega) (by omega)
  · rw [hlen'] at hj
    rw [hka, hva, lookupLast_snoc]
    by_cases h1 : j < i
    · simp only [h1, ite_true]
      rw [if_neg (Ne.symm (hnew j (by omega)))]; exact hv j (by omega)
    · by_cases h2 : j = i
      · simp [h1, h2]
      · simp only [h1, h2, ite_false]
        rw [if_neg (Ne.symm (hnew (j - 1) (by omega)))]; exact hv (j - 1) (by omega)
  · rw [keysOf_snoc, if_neg hmem, List.mem_append, List.mem_singleton] at hk'
    rcases hk' with hk' | hk'
    · obtain ⟨j, hj, hjk⟩ := hkeys k hk'
      by_cases hji : j < i
      · exact ⟨j, by omega, by rw [hka, if_pos hji]; exact hjk⟩
      · refine ⟨j + 1, by omega, ?_⟩
        rw [hka, if_neg (by omega), if_neg (by omega)]
        simpa using hjk
    · exact ⟨i, by omega, by rw [hka]; simp [hk']⟩
  · rw [hlen', keysOf_snoc, if_neg hmem, List.length_append, hlen]; rfl

/-- `put_entry` adds the pair of `entry` to the map. -/
theorem put_entry_ok (text : Str) (v : alloc.vec.Vec (dir.args.Entry Std.U32))
    (acc : List (List Nat × Nat)) (e : dir.args.Entry Std.U32) (hr : PairsRep text v.val acc)
    (he : rangeOk text e.start.val e.end.val = true) (v' : alloc.vec.Vec (dir.args.Entry Std.U32))
    (h : dir.args.put_entry text v e = ok v') :
    PairsRep text v'.val (acc ++ [(nats (strRange text e.start.val e.end.val).val, e.value.val)]) := by
  obtain ⟨hk, hs, hv, hkeys, hlen⟩ := hr
  unfold dir.args.put_entry at h
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, he, ite_true, bind_ok,
    lift, core.option.Option.unwrap_or] at h
  obtain ⟨⟨b, idx⟩, hse, h⟩ := bind_eq_ok h
  have hk' : KeysOk text (alloc.vec.Vec.deref v).val := by rw [deref_val]; exact hk
  have hs' : SortedKeys text (alloc.vec.Vec.deref v).val := by rw [deref_val]; exact hs
  obtain ⟨ht, hf⟩ := search_ok _ _ _ hk' hs' _ hse
  rw [deref_val] at ht hf
  have hr : PairsRep text v.val acc := ⟨hk, hs, hv, hkeys, hlen⟩
  cases b with
  | true =>
    obtain ⟨hlt, hkey⟩ := ht rfl
    dsimp only at hlt hkey
    change (if true = true then _ else _) = ok v' at h
    rw [if_pos rfl] at h
    obtain ⟨⟨x, v1⟩, hrm, h⟩ := bind_eq_ok h
    have hv1 : v1.val = v.val.eraseIdx idx.val := by
      unfold alloc.vec.Vec.remove at hrm
      split at hrm
      · simp only [ok.injEq, Prod.mk.injEq] at hrm; rw [← hrm.2, alloc.vec.Vec.from_val]
      · simp at hrm
    unfold dir.args.insert_at at h
    change (dite (idx.val ≤ v1.length) _ _) = ok v' at h
    have hle : idx.val ≤ v1.length := by
      simp only [alloc.vec.Vec.length, hv1, List.length_eraseIdx, hlt, ite_true]; omega
    rw [dif_pos hle] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      rw [alloc.vec.Vec.from_val, hv1, eraseIdx_insertIdx _ _ _ hlt]
      exact rep_set text v.val acc e idx.val hr he hlt hkey
    · simp at h
  | false =>
    obtain ⟨hle, hlo, hhi⟩ := hf rfl
    dsimp only at hle hlo hhi
    change (if false = true then _ else _) = ok v' at h
    rw [if_neg (by decide)] at h
    unfold dir.args.insert_at at h
    rw [dif_pos (by simpa [alloc.vec.Vec.length] using hle)] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      rw [alloc.vec.Vec.from_val]
      exact rep_insert text v.val acc e idx.val hr he hle hlo hhi
    · simp at h

/-! ## Decimal values -/

theorem foldl_digits_ge (acc : Nat) (l : List Nat) :
    acc ≤ l.foldl (fun a d => a * 10 + (d - 48)) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldl_cons]
    exact le_trans (by omega) (ih (acc * 10 + (d - 48)))

/-- The digit loop of `from_str` succeeds exactly on decimal digits whose value stays in bound. -/
theorem parseDecDigits_opt (bound : Nat) (ov : core.num.error.IntErrorKind) :
    ∀ (acc : Nat) (l : List Std.U8), acc ≤ bound →
      (parseDecDigits bound ov acc l).toOption =
        if (nats l).all isDigit = true ∧ (nats l).foldl (fun a d => a * 10 + (d - 48)) acc ≤ bound
        then some ((nats l).foldl (fun a d => a * 10 + (d - 48)) acc) else none
  | acc, [], ha => by simp [parseDecDigits, ha, Except.toOption]
  | acc, b :: rest, ha => by
    have hn : nats (b :: rest) = b.val :: nats rest := rfl
    rw [hn, List.all_cons, List.foldl_cons]
    unfold parseDecDigits decDigit
    by_cases hd : 0x30 ≤ b.val ∧ b.val ≤ 0x39
    · have hdig : isDigit b.val = true := by simp [isDigit]; omega
      rw [if_pos hd]
      simp only [hdig, Bool.true_and]
      by_cases hb : acc * 10 + (b.val - 0x30) ≤ bound
      · rw [if_pos hb, parseDecDigits_opt bound ov _ rest hb]
      · rw [if_neg hb]
        have := foldl_digits_ge (acc * 10 + (b.val - 48)) (nats rest)
        rw [if_neg (by omega)]; rfl
    · have hdig : isDigit b.val = false := by simp [isDigit]; omega
      rw [if_neg hd]
      simp [hdig, Except.toOption]

theorem nats_eq_nil {l : List Std.U8} : nats l = [] ↔ l = [] := by simp [nats]

theorem decU32_of (l ds : List Nat)
    (h : (match l with | 43 :: d :: r => d :: r | _ => l) = ds) :
    decU32 l = if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ u32Max
      then some (digitsVal ds) else none := by
  subst h; rfl

theorem dec_fin (X : List Nat) (hX : X ≠ []) :
    (if X.all isDigit = true ∧ X.foldl (fun a d => a * 10 + (d - 48)) 0 ≤ 4294967295
      then some (X.foldl (fun a d => a * 10 + (d - 48)) 0) else none) =
    (if X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ u32Max then some (digitsVal X) else none) := by
  by_cases h : X.all isDigit = true ∧ X.foldl (fun a d => a * 10 + (d - 48)) 0 ≤ 4294967295
  · rw [if_pos h, if_pos (show X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ u32Max from
      ⟨hX, h.1, h.2⟩)]; rfl
  · rw [if_neg h, if_neg (show ¬ (X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ u32Max) from
      fun h' => h ⟨h'.2.1, h'.2.2⟩)]

/-- `from_str` of a `u32` reads `decU32`, as an option. -/
theorem parseUnsignedDec_opt (l : List Std.U8) :
    (parseUnsignedDec 4294967295 l).toOption = decU32 (nats l) := by
  match l with
  | [] => rfl
  | [b] =>
    have hn : nats [b] = [b.val] := rfl
    have hds : (match [b.val] with | 43 :: d :: r => d :: r | _ => [b.val]) = [b.val] := by
      split
      · rename_i h; simp at h
      · rfl
    simp only [parseUnsignedDec]
    rw [hn, decU32_of _ _ hds]
    by_cases hs : b.val = 0x2B ∨ b.val = 0x2D
    · rw [if_pos hs]
      have : isDigit b.val = false := by simp [isDigit]; omega
      rw [if_neg (by simp [this])]; rfl
    · rw [if_neg hs, parseDecDigits_opt _ _ 0 _ (by omega), hn]
      exact dec_fin _ (by simp)
  | b :: c :: rest =>
    simp only [parseUnsignedDec]
    by_cases hp : b.val = 0x2B
    · have hn : nats (b :: c :: rest) = 43 :: nats (c :: rest) := by
        show b.val :: nats (c :: rest) = _; rw [hp]
      have hds : (match 43 :: nats (c :: rest) with
          | 43 :: d :: r => d :: r
          | _ => 43 :: nats (c :: rest)) = nats (c :: rest) := rfl
      rw [if_pos hp, parseDecDigits_opt _ _ 0 _ (by omega), hn, decU32_of _ _ hds]
      exact dec_fin _ (by simp [nats])
    · rw [if_neg hp, parseDecDigits_opt _ _ 0 _ (by omega)]
      have hn : nats (b :: c :: rest) = b.val :: c.val :: nats rest := rfl
      have hds : (match b.val :: c.val :: nats rest with
          | 43 :: d :: r => d :: r
          | _ => b.val :: c.val :: nats rest) = b.val :: c.val :: nats rest := by
        split
        · rename_i h; simp only [List.cons.injEq] at h; omega
        · rfl
      rw [hn, decU32_of _ _ hds]
      exact dec_fin _ (by simp)

theorem decU32_le {l : List Nat} {n : Nat} (h : decU32 l = some n) : n ≤ 4294967295 := by
  have key : ∀ ds : List Nat, (if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ u32Max
      then some (digitsVal ds) else none) = some n → n ≤ 4294967295 := by
    intro ds hd
    by_cases hc : ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ u32Max
    · rw [if_pos hc] at hd; simp only [Option.some.injEq] at hd; subst hd; exact hc.2.2
    · rw [if_neg hc] at hd; cases hd
  unfold decU32 at h
  exact key _ h

/-- `u32::from_str` reads `decU32`. -/
theorem u32_from_str_ok (s : Str) (n : Std.U32) :
    U32.Insts.CoreStrTraitsFromStrParseIntError.from_str s = ok (.Ok n) →
      decU32 (nats s.val) = some n.val := by
  intro h
  unfold U32.Insts.CoreStrTraitsFromStrParseIntError.from_str at h
  have ho := parseUnsignedDec_opt s.val
  cases hp : parseUnsignedDec 4294967295 s.val with
  | error k => rw [hp] at h; simp [intResult] at h
  | ok m =>
    rw [hp] at h ho
    simp only [intResult, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    simp only [Except.toOption] at ho
    have hm := decU32_le ho.symm
    rw [← ho]
    show some m = some (BitVec.ofNat 32 m).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem u32_from_str_err (s : Str) (e : core.num.error.ParseIntError) :
    U32.Insts.CoreStrTraitsFromStrParseIntError.from_str s = ok (.Err e) →
      decU32 (nats s.val) = none := by
  intro h
  unfold U32.Insts.CoreStrTraitsFromStrParseIntError.from_str at h
  have ho := parseUnsignedDec_opt s.val
  cases hp : parseUnsignedDec 4294967295 s.val with
  | error k => rw [hp] at ho; rw [← ho]; rfl
  | ok m => rw [hp] at h; simp [intResult] at h

/-! ## Pieces between spaces -/

/-! ## One piece -/

/-- What one piece does to the pairs: the piece between `start` and `end`, read by `keyValue`,
refuses the line, or joins the map, which may then hold too many keys. -/
def PieceOut (field : Str) (acc : List (List Nat × Nat)) (pc : List Nat) (text : Str)
    (x : core.result.Result Unit dir.ParseError × dir.args.PairParser Std.U32) : Prop :=
  x.2.field = field ∧
  match keyValue pc with
  | none => x.1 = .Err (.InvalidArgument field)
  | some kv =>
    if pairsMax < (keysOf (acc ++ [kv])).length then x.1 = .Err (.TooMany field)
    else x.1 = .Ok () ∧ PairsRep text x.2.entries.val (acc ++ [kv])

theorem piece_ok (text : Str) (ha : asciiBounded (nats text.val)) (pp : dir.args.PairParser Std.U32)
    (acc : List (List Nat × Nat)) (hr : PairsRep text pp.entries.val acc) (st en : Std.Usize)
    (hse : st.val ≤ en.val) (hel : en.val ≤ text.val.length)
    (hs0 : isCharBoundary text st.val = true) (he0 : isCharBoundary text en.val = true)
    (x : core.result.Result Unit dir.ParseError × dir.args.PairParser Std.U32)
    (h : dir.args.PairParser.Insts.Anon_rpc_torDirArgsPiecesAParseError.piece
      U32.Insts.CoreStrTraitsFromStrParseIntError pp text st en = ok x) :
    PieceOut pp.field acc (((nats text.val).drop st.val).take (en.val - st.val)) text x := by
  unfold dir.args.PairParser.Insts.Anon_rpc_torDirArgsPiecesAParseError.piece at h
  have hro : rangeOk text st.val en.val = true := by simp [rangeOk, hse, hs0, he0]
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hro, ite_true, bind_ok, lift, core.option.Option.unwrap_or, as_bytes_bind] at h
  have hpa : asciiBounded (nats (strRange text st.val en.val).val) :=
    asciiBounded_infix (strRange_infix _ _ _) ha
  have hpc : nats (strRange text st.val en.val).val =
      ((nats text.val).drop st.val).take (en.val - st.val) := by
    simp [strRange_val, nats, List.map_drop, List.map_take]
  have hpl : (strRange text st.val en.val).val.length = en.val - st.val := by
    simp [strRange_val]; omega
  generalize hP : strRange text st.val en.val = pair at h hpa hpc hpl
  obtain ⟨eq, heq, h⟩ := bind_eq_ok h
  obtain ⟨-, hel', hne, hat⟩ := byte_from_ok pair 0#usize 61#u8 (by simp) eq heq
  have htw : ((nats pair.val).takeWhile (· != 61)).length = eq.val :=
    takeWhile_len_of_index _ 61 eq.val (by simpa [nats] using hel')
      (fun k hk => nats_ne _ _ _ (hne k (by simp) hk))
      (fun hl => nats_eq _ _ _ (hat (by simpa [nats] using hl)))
  simp only [core.str.Str.len, Slice.len, bind_ok] at h
  unfold PieceOut
  rw [← hpc]
  unfold keyValue
  simp only [htw]
  by_cases hq : eq = Slice.len pair
  · rw [if_pos hq] at h
    simp only [ok.injEq] at h; subst h
    have : eq.val = (nats pair.val).length := by rw [hq]; simp [nats, Slice.len_val, Slice.length]
    rw [if_pos this]
    exact ⟨rfl, rfl⟩
  · rw [if_neg hq] at h
    have hlt : eq.val < pair.val.length := by
      have : eq.val ≠ pair.val.length := fun h' => hq (UScalar.eq_of_val_eq (by
        simp [Slice.len_val, Slice.length, h']))
      omega
    have hnl : ¬ eq.val = (nats pair.val).length := by simp [nats]; omega
    rw [if_neg hnl]
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = eq.val + 1 := by
      have := post_of_eq (Usize.add_spec (x := eq) (y := 1#usize) (by scalar_tac)) hi1; simpa using this
    have h61 := hat hlt
    have hb1 : isCharBoundary pair i1.val = true := by
      rw [hi1v]; exact bnd_after pair hpa eq.val 61#u8 h61 (by decide)
    simp only [core.str.Str.get,
      core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hb1, ite_true,
      bind_ok, lift, core.option.Option.unwrap_or, core.str.Str.parse] at h
    have hs1 : nats (strFrom pair i1.val).val = (nats pair.val).drop (eq.val + 1) := by
      simp [strFrom, Slice.from_val, nats, List.map_drop, hi1v]
    obtain ⟨r, hpr, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      have hd := u32_from_str_err _ _ hpr
      rw [hs1] at hd
      simp only [ok.injEq] at h; subst h
      rw [hd]
      exact ⟨rfl, rfl⟩
    | Ok value =>
      have hd := u32_from_str_ok _ _ hpr
      rw [hs1] at hd
      rw [hd]
      simp only [Option.map_some]
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi2v : i2.val = st.val + eq.val := by
        have := post_of_eq (Usize.add_spec (x := st) (y := eq) (by scalar_tac)) hi2; simpa using this
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      have hpt : pair.val[eq.val]? = text.val[st.val + eq.val]? := by
        rw [← hP, strRange_val, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have hre : rangeOk text st.val i2.val = true := by
        rw [hi2v]
        have hb : isCharBoundary text (st.val + eq.val) = true :=
          bnd_ascii text _ 61#u8 (by rw [← hpt]; exact h61) (by decide)
        simp [rangeOk, hs0, hb]
      have hrep := put_entry_ok text pp.entries acc { start := st, «end» := i2, value := value } hr hre v hv
      have hkey : nats (strRange text st.val i2.val).val = (nats pair.val).takeWhile (· != 61) := by
        rw [← take_length_takeWhile, htw, hi2v, hpc, List.take_take, Nat.min_eq_left (by omega)]
        simp [strRange_val, nats, List.map_drop, List.map_take]
      simp only at hrep
      rw [hkey] at hrep
      generalize hK : (nats pair.val).takeWhile (· != 61) = K at hrep ⊢
      have hlen := hrep.2.2.2.2
      have hPM : dir.PARAMS_MAX.val = 1024 := by unfold dir.PARAMS_MAX; rfl
      have hc : (v.len > dir.PARAMS_MAX) ↔ pairsMax < (keysOf (acc ++ [(K, value.val)])).length := by
        simp only [gt_iff_lt, UScalar.lt_equiv]
        rw [hPM, alloc.vec.Vec.len_val, alloc.vec.Vec.length, hlen]; rfl
      show x.2.field = pp.field ∧ (if pairsMax < (keysOf (acc ++ [(K, value.val)])).length
        then x.1 = .Err (.TooMany pp.field)
        else x.1 = .Ok () ∧ PairsRep text x.2.entries.val (acc ++ [(K, value.val)]))
      by_cases hm : pairsMax < (keysOf (acc ++ [(K, value.val)])).length
      · rw [if_pos hm]
        rw [if_pos (hc.mpr hm)] at h
        simp only [ok.injEq] at h; subst h
        exact ⟨rfl, rfl⟩
      · rw [if_neg hm]
        rw [if_neg (fun h' => hm (hc.mp h'))] at h
        simp only [ok.injEq] at h; subst h
        exact ⟨rfl, rfl, hrep⟩

/-! ## The pieces of a line -/

/-- The map a pair reader holds, for the field `field`. -/
def PairRep (text field : Str) (acc : List (List Nat × Nat)) (pp : dir.args.PairParser Std.U32) :
    Prop :=
  PairsRep text pp.entries.val acc ∧ pp.field = field

/-- The reader's error for a refusal of the line `field`. -/
def PairErr (field : Str) : WRefusal → dir.ParseError → Prop
  | .invalid, e => e = .InvalidArgument field
  | .tooMany, e => e = .TooMany field

theorem pair_piece_spec (text : Str) (ha : asciiBounded (nats text.val)) (field : Str) :
    PieceSpec (dir.args.PairParser.Insts.Anon_rpc_torDirArgsPiecesAParseError
      U32.Insts.CoreStrTraitsFromStrParseIntError) text pairStep (PairRep text field)
      (PairErr field) := by
  intro acc pp st en ⟨hr, hfd⟩ hse hen hb hbe x hx
  obtain ⟨hf, hpo⟩ := piece_ok text ha pp acc hr st en hse hen hb hbe x hx
  generalize hpc : ((nats text.val).drop st.val).take (en.val - st.val) = pc at hpo ⊢
  unfold pairStep
  cases hkv : keyValue pc with
  | none =>
    rw [hkv] at hpo; simp only at hpo
    rw [hpo]
    exact ⟨.invalid, rfl, by rw [← hfd]; rfl⟩
  | some kv =>
    rw [hkv] at hpo; simp only at hpo
    by_cases hm : pairsMax < (keysOf (acc ++ [kv])).length
    · rw [if_pos hm] at hpo
      rw [hpo]; dsimp only; rw [if_pos hm]
      exact ⟨.tooMany, rfl, by rw [← hfd]; rfl⟩
    · rw [if_neg hm] at hpo
      obtain ⟨h1, hrep⟩ := hpo
      rw [h1]; dsimp only; rw [if_neg hm]
      exact ⟨acc ++ [kv], rfl, hrep, hf.trans hfd⟩

theorem pairs_empty (text : Str) : PairsRep text [] [] :=
  ⟨(fun e he => by simp at he), (fun a b _ hb => by simp at hb), (fun j hj => by simp at hj),
    (fun k hk => by simp [keysOf] at hk), (by simp [keysOf])⟩

/-- `param_values` reads the pairs of the pieces of the text between spaces (`pairsRead`), or
refuses the line as `pairsRead` does. -/
theorem param_values_ok (text : Str) (ha : asciiBounded (nats text.val)) (field : Str)
    (x : core.result.Result (dir.args.Pairs Std.U32) dir.ParseError)
    (h : dir.args.param_values U32.Insts.CoreStrTraitsFromStrParseIntError text field = ok x) :
    match x with
    | .Ok pairs => pairs.text = text ∧ ∃ acc, pairsRead [] (splitSp (nats text.val)) = .ok acc ∧
        PairsRep text pairs.entries.val acc
    | .Err e => (e = .InvalidArgument field ∧ pairsRead [] (splitSp (nats text.val)) = .error .invalid) ∨
        (e = .TooMany field ∧ pairsRead [] (splitSp (nats text.val)) = .error .tooMany) := by
  unfold dir.args.param_values at h
  obtain ⟨⟨r, parser⟩, hsp, h⟩ := bind_eq_ok h
  have hend := split_spec _ text ha 32#u8 (by decide) true pairStep (PairRep text field)
    (PairErr field) (pair_piece_spec text ha field) [] _ (by exact ⟨pairs_empty text, rfl⟩) _ hsp
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [ok.injEq] at h; subst h
    obtain ⟨acc, hra, hrep, -⟩ := hend
    exact ⟨rfl, acc, hra, hrep⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    obtain ⟨e', he, rfl⟩ := (from_residual_same _ _).mp h
    cases he
    obtain ⟨er, hra, hre⟩ := hend
    cases er with
    | invalid => exact Or.inl ⟨hre, hra⟩
    | tooMany => exact Or.inr ⟨hre, hra⟩

/-! ## The weight -/

theorem lit_bandwidth : nats (toStr "Bandwidth").val = ascii "Bandwidth" := by decide +kernel
theorem lit_unmeasured : nats (toStr "Unmeasured").val = ascii "Unmeasured" := by decide +kernel

/-- The weight as the specification writes it. -/
def weightSpec : dir.consensus.Weight → WeightOf
  | .Measured n => .measured n.val
  | .Unmeasured n => .unmeasured n.val

/-- `weight` of the pairs of a `w` line is `weightOf`. -/
theorem weight_ok (p : dir.args.Pairs Std.U32) (acc : List (List Nat × Nat))
    (hr : PairsRep p.text p.entries.val acc) (w : dir.consensus.Weight)
    (h : dir.consensus.weight (some p) = ok (.Ok w)) : weightOf acc = some (weightSpec w) := by
  unfold dir.consensus.weight at h
  simp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hb := pairs_get_ok p acc hr _ o ho
  rw [lit_bandwidth] at hb
  unfold weightOf
  cases o with
  | none =>
    simp at hb h; rw [← hb]; subst h; rfl
  | some bw =>
    simp only [Option.map_some] at hb
    rw [← hb]
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    have hu := pairs_get_ok p acc hr _ o1 ho1
    rw [lit_unmeasured] at hu
    cases o1 with
    | none => simp at hu h; rw [← hu]; subst h; rfl
    | some u =>
      simp only [Option.map_some] at hu
      rw [← hu]
      simp only at h
      split at h
      · simp only [ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp only [weightSpec]; rfl
      · simp only [ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp only [weightSpec]; rfl
      · simp at h

/-! ## The `w` item of an entry -/

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

/-- What `RouterScan`'s `item` leaves as the weight pairs: the ones before, or, for a `w` item,
the pairs `param_values` read from the item's arguments after their spaces. -/
theorem router_item_weight (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.weight = s.items.weight ∨
      nats i.keyword.val = [119] ∧ ∃ (t : Str) (v1 : dir.lex.Args) (p : dir.args.Pairs Std.U32),
        dir.lex.Args.remaining { rest := i.args } = ok (t, v1) ∧
        dir.args.param_values U32.Insts.CoreStrTraitsFromStrParseIntError t (toStr "w") =
          ok (.Ok p) ∧ s'.items.weight = some p := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, lit_a, lit_s, lit_v, lit_pr,
    lit_w, lit_p, lit_id, lit_stats] at h
  by_cases hs : nats i.keyword.val = [119]
  · simp only [hs, decide_true, ite_true] at h
    simp (config := { decide := true }) only [ite_false, decide_false, Bool.false_eq_true] at h
    obtain ⟨⟨t, v1⟩, hrem, h⟩ := bind_eq_ok h
    obtain ⟨r0, hpv, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
      left; rw [← h.2]
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r1, o⟩, honce, h⟩ := bind_eq_ok h
      have hw : s'.items.weight = o := by
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1 <;>
          subst hcf1 <;> simp only at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
          simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
      rcases once_out _ _ _ _ _ honce with ho | ho
      · left; rw [hw, ho]
      · right; exact ⟨hs, t, v1, p, hrem, hpv, by rw [hw, ho]⟩
  · left
    simp only [hs, decide_false, Bool.false_eq_true, ite_false] at h
    crunch
    all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
    all_goals (first
      | rfl
      | (simp; done)
      | (have hc := check_items _ _ _ _ (by assumption); simp [hc]))

theorem ascii_w : ascii "w" = [119] := by decide

/-- The weight pairs a router scan holds are the pairs of a `w` line of `T`. -/
def WeightFrom (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  ∀ p : dir.args.Pairs Std.U32, sc.items.weight = some p → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "w" ∧ ∃ acc,
      pairsRead [] (splitSp (nats (i.args.val.dropWhile (fun y => isWs y.val)))) = .ok acc ∧
      PairsRep p.text p.entries.val acc

theorem router_item_weight_from (T : Str) (ha : asciiBounded (nats T.val))
    (s : dir.consensus.RouterScan) (i : dir.lex.Item) (hs : WeightFrom T s)
    (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => WeightFrom T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ hx
  rcases router_item_weight s i r s' hx with he | ⟨hkw, t, v1, p, hrem, hpv, he⟩
  · intro p hp; rw [he] at hp; exact hs p hp
  · intro p' hp'
    rw [he] at hp'; simp only [Option.some.injEq] at hp'; subst hp'
    have hargs := item_args_ascii ha hin hk
    have ht := okSpec_of_eq (remaining_spec { rest := i.args } hargs) hrem
    have hta : asciiBounded (nats t.val) := by
      apply asciiBounded_infix _ hargs
      rw [ht]; exact (List.dropWhile_suffix _).isInfix
    have hp := param_values_ok t hta _ _ hpv
    simp only at hp
    obtain ⟨hpt, acc, hra, hrep⟩ := hp
    refine ⟨i, hin, by rw [ascii_w]; exact hkw, acc, ?_, by rw [hpt]; exact hrep⟩
    simp only at ht
    rw [← ht]; exact hra

/-- An entry `router_status` returns has the weight `weightOf` gives (dir-spec item `w`): of the
pairs of a `w` line of the text, or of no pairs when the entry has no `w` line. -/
theorem router_status_weight (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ acc, weightOf acc = some (weightSpec rs.weight) ∧
      (acc = [] ∨ ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "w" ∧
        pairsRead [] (splitSp (nats (i.args.val.dropWhile (fun y => isWs y.val)))) = .ok acc) := by
  obtain ⟨l1, l2, s0, s1, hl1, -, -, -, -, hw0, -, hsec, -, -, hw1, -⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (WeightFrom lexer.text) l1
    (fun s i hs hin hk => router_item_weight_from lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    (by intro p hp; rw [hw0] at hp; cases hp)) hsec).2
  cases hwo : s1.items.weight with
  | none =>
    rw [hwo] at hw1
    simp only [dir.consensus.weight, ok.injEq, core.result.Result.Ok.injEq] at hw1
    refine ⟨[], ?_, Or.inl rfl⟩
    rw [← hw1]; decide
  | some p =>
    rw [hwo] at hw1
    obtain ⟨i, hin, hkw, acc, hra, hrep⟩ := hP p hwo
    exact ⟨acc, weight_ok p acc hrep _ hw1, Or.inr ⟨i, hin, hkw, hra⟩⟩

end AnonRpcTor.Proofs.Dir
