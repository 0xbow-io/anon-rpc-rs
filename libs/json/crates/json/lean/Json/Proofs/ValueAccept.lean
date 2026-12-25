/-
What a decoded `Value` says of its text. Where `from_slice::<Value>` answers, the value it read
nests within `DEPTH_MAX` (`Within 127`), repeats no name in an object, and holds only numbers the
decoder takes (`Decodable`, `value_from_slice_accepts`).
-/
module
public import Json.Proofs.ValueDecode
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json
open rfc8259

theorem utf8_inj {s t : String} (h : utf8 s = utf8 t) : s = t := by
  unfold utf8 at h
  have h2 : s.toByteArray.data.toList = t.toByteArray.data.toList := by
    have := congrArg (List.map fun (x : Std.U8) => (⟨x.bv⟩ : UInt8)) h
    simpa [List.map_map, Function.comp_def] using this
  have h3 : s.toByteArray = t.toByteArray := by
    cases hs : s.toByteArray; cases ht : t.toByteArray
    rw [hs, ht] at h2; simp at h2; rw [h2]
  exact String.toByteArray_inj.mp h3

/-- Two names that stand for different octets. -/
def Apart (a b : Text × JVal) : Prop := ∀ d, Unescapes a.1 d → ¬ Unescapes b.1 d

theorem Apart.symm {a b} (h : Apart a b) : Apart b a := fun d hb ha => h d ha hb

theorem not_repeats_iff {ms : List (Text × JVal)} : ¬ RepeatsName ms ↔ ms.Pairwise Apart := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i k hi hk hik d hd hd'
    exact h ⟨i, k, hi, hk, Nat.ne_of_lt hik, d, hd, hd'⟩
  · rintro h ⟨i, k, hi, hk, hik, d, hd, hd'⟩
    rcases Nat.lt_or_gt_of_ne hik with hl | hl
    · exact h i k hi hk hl d hd hd'
    · exact h k i hk hi hl d hd' hd

theorem members_mem : ∀ {ms : List (Text × JVal)} {es : List (String × value.Value)},
    DenotesMembers ms es → ∀ b ∈ ms, ∃ e ∈ es, Unescapes b.1 (utf8 e.1)
  | _, _, .nil => fun _ hb => absurd hb List.not_mem_nil
  | _, _, .cons hk _ hm => fun b hb => (List.mem_cons.mp hb).elim
      (fun e => ⟨_, List.mem_cons_self, e ▸ hk⟩)
      (fun hb => let ⟨e, he, h⟩ := members_mem hm b hb; ⟨e, List.mem_cons_of_mem _ he, h⟩)

theorem members_apart : ∀ {ms : List (Text × JVal)} {es : List (String × value.Value)},
    DenotesMembers ms es → (es.map Prod.fst).Nodup → ms.Pairwise Apart
  | _, _, .nil, _ => .nil
  | _, _, .cons (k := k) hk _ hm, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine List.Pairwise.cons ?_ (members_apart hm hn.2)
    intro b hb d hd hd'
    obtain ⟨e, he, he'⟩ := members_mem hm b hb
    have h1 := Unescapes.unique hk hd
    have h2 := Unescapes.unique he' hd'
    have : k = e.1 := utf8_inj (h1.trans h2.symm)
    exact hn.1 (this ▸ List.mem_map_of_mem he)

mutual
theorem Denotes.decodable : ∀ {j x}, Denotes j x → Decodable j
  | _, _, .null => .null
  | _, _, .tru => .tru
  | _, _, .fls => .fls
  | _, _, .num ht hn => .num ⟨_, _, ht, hn⟩
  | _, _, .str h => .str ⟨_, h⟩
  | _, _, .arr h => .arr (DenotesAll.decodable h)
  | _, _, .obj hp hm hn => .obj (fun m hm' => let ⟨e, _, he⟩ := members_mem hm m (hp.mem_iff.mpr hm'); ⟨e.1, he⟩)
      (not_repeats_iff.mpr ((hp.pairwise_iff fun h => h.symm).mp
      (members_apart hm hn))) (fun m hm' => DenotesMembers.decodable hm m (hp.mem_iff.mpr hm'))
theorem DenotesAll.decodable : ∀ {js xs}, DenotesAll js xs → ∀ j ∈ js, Decodable j
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons hj hs => fun j h => (List.mem_cons.mp h).elim
      (fun e => e ▸ Denotes.decodable hj) (DenotesAll.decodable hs j)
theorem DenotesMembers.decodable : ∀ {ms es}, DenotesMembers ms es → ∀ m ∈ ms, Decodable m.2
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons _ hj hs => fun m h => (List.mem_cons.mp h).elim
      (fun e => e ▸ Denotes.decodable hj) (DenotesMembers.decodable hs m)
end

/-- RFC 8259 §2, §4, §6 and §9: where `from_slice::<Value>` answers `Ok x`, the bytes are a JSON
text whose value nests within `DEPTH_MAX`, repeats no name in an object and holds only numbers the
decoder takes, and `x` is that value. -/
theorem value_from_slice_accepts {bytes : Slice Std.U8} {x : value.Value} (fits : scan.Fits bytes)
    (h : from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x)) :
    ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j ∧ Denotes j x := by
  obtain ⟨⟨j, hd⟩, hall⟩ := read.value_from_slice_sound fits h
  obtain ⟨hx, hw⟩ := hall j hd
  exact ⟨j, hd, hw, Denotes.decodable hx, hx⟩

end json
