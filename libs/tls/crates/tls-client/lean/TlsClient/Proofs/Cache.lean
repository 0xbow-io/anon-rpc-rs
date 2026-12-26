import TlsClient.Proofs.Checks
import TlsClient.Proofs.Agree

/-!
# The cache of each endpoint's group

`FixedGroupCache` remembers the group that each of at most `N` servers chose last. `put_spec` says
that after `put` the server has that group, and that every other server keeps its own, except the
one that gave up its slot. A server gives up its slot only when no slot was free, and only if none
was stored before it. `get_spec` says that `get` returns the group the server has.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.CacheP

open TlsClient.CodecP TlsClient.RecordP TlsClient.ChecksP TlsClient.AgreeP

variable {N : Std.Usize}

/-- The server name an entry holds. -/
def nameOf (e : cache.Entry) : List Std.U8 := e.name.val.take e.len.val

/-- Slot `i` of the cache holds `e`. -/
def At (c : cache.FixedGroupCache N) (i : Nat) (e : cache.Entry) : Prop :=
  c.entries.val[i]? = some (some e)

/-- The cache has `server`'s group as `g`. -/
def Holds (c : cache.FixedGroupCache N) (server : List Std.U8) (g : group.NamedGroup) : Prop :=
  ∃ i e, At c i e ∧ nameOf e = server ∧ e.group = g

/-- What `default` establishes and `put` keeps: each entry has a name that fits and the time it was
stored, and no two have the same name. -/
structure Valid (c : cache.FixedGroupCache N) : Prop where
  entry : ∀ i e, At c i e → e.len.val ≤ 253 ∧ 1 ≤ e.used.val ∧ e.used.val ≤ c.clock.val
  distinct : ∀ i j e f, At c i e → At c j f → nameOf e = nameOf f → i = j

theorem at_lt {c : cache.FixedGroupCache N} {i : Nat} {e : cache.Entry} (h : At c i e) :
    i < N.val := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rwa [c.entries.property] at this

/-- A cache that holds nothing, as `default` makes it. -/
theorem default_spec :
    cache.FixedGroupCache.Insts.CoreDefaultDefault.default N ⦃ c =>
      Valid c ∧ c.clock.val = 0 ∧ ∀ server g, ¬ Holds c server g ⦄ := by
  unfold cache.FixedGroupCache.Insts.CoreDefaultDefault.default
  have hno : ∀ i e, ¬ At ({ entries := Array.repeat N none, clock := 0#u64 } :
      cache.FixedGroupCache N) i e := by
    intro i e h
    simp only [At, Array.repeat] at h
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
    simp at h
  simp only [WP.spec_ok]
  exact ⟨⟨fun i e h => absurd h (hno i e), fun i _ e _ h => absurd h (hno i e)⟩, rfl,
    fun _ _ ⟨i, e, h, _⟩ => hno i e h⟩

theorem find_spec {c : cache.FixedGroupCache N} (hlen : ∀ i e, At c i e → e.len.val ≤ 253)
    (server : Slice Std.U8) :
    cache.FixedGroupCache.find c server ⦃ r => match r with
      | none => ∀ i e, At c i e → nameOf e ≠ server.val
      | some i => ∃ e, At c i.val e ∧ nameOf e = server.val ⦄ := by
  unfold cache.FixedGroupCache.find cache.FixedGroupCache.find_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => N.val - i.val)
    (fun i => ∀ j e, j < i.val → At c j e → nameOf e ≠ server.val)
  · intro i hinv
    unfold cache.FixedGroupCache.find_loop.body
    by_cases hlt : i < N
    swap
    · rw [ite_of_neg hlt, WP.spec_ok]
      exact fun j e he => hinv j e (by have := at_lt he; scalar_tac) he
    rw [ite_of_pos hlt]
    have hi : i.val < c.entries.val.length := by rw [c.entries.property]; scalar_tac
    step as ⟨o, ho⟩
    have hat : c.entries.val[i.val]? = some o := by
      rw [List.getElem?_eq_getElem hi, ho]
    cases o with
    | none =>
      simp only
      step as ⟨i1, hi1⟩
      refine ⟨fun j e hj he => ?_, by scalar_tac⟩
      by_cases hji : j = i.val
      · subst hji; simp [At, hat] at he
      · exact hinv j e (by omega) he
    | some e =>
      simp only
      have hl := hlen i.val e hat
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := e.len } e.name.to_slice (by simp [Slice.length, Array.to_slice]; exact hl)
        as ⟨s, hs, hsl⟩
      have hs' : s.val = nameOf e := by rw [hs]; simp [nameOf, List.slice, Array.to_slice]
      rw [slice_eq8, bytesEq_bs]
      simp only [bind_ok]
      by_cases heq : s.val = server.val
      · simp only [heq, decide_true, ite_true, WP.spec_ok]
        exact ⟨e, hat, by rw [← hs', heq]⟩
      · simp only [heq, decide_false, Bool.false_eq_true, ite_false]
        step as ⟨i1, hi1⟩
        refine ⟨fun j f hj hf => ?_, by scalar_tac⟩
        by_cases hji : j = i.val
        · subst hji
          have : f = e := by simpa [At, hat] using hf.symm
          rw [this, ← hs']; exact heq
        · exact hinv j f (by omega) hf
  · intro j e hj; simp at hj

/-- When slot `i` was last stored, 0 for a free slot. -/
def storedAt (c : cache.FixedGroupCache N) (i : Nat) : Nat :=
  match c.entries.val[i]? with
  | some (some e) => e.used.val
  | _ => 0

theorem stored_spec (c : cache.FixedGroupCache N) (i : Std.Usize) (hi : i.val < N.val) :
    cache.FixedGroupCache.stored c i ⦃ u => u.val = storedAt c i.val ⦄ := by
  unfold cache.FixedGroupCache.stored
  have hi' : i.val < c.entries.val.length := by rw [c.entries.property]; exact hi
  step as ⟨o, ho⟩
  have hat : c.entries.val[i.val]? = some o := by
    rw [List.getElem?_eq_getElem hi', ho]
  cases o <;> simp [storedAt, hat]

theorem victim_spec (c : cache.FixedGroupCache N) (hN : 0 < N.val) :
    cache.FixedGroupCache.victim c ⦃ v => v.val < N.val ∧
      ∀ j < N.val, storedAt c v.val ≤ storedAt c j ⦄ := by
  unfold cache.FixedGroupCache.victim cache.FixedGroupCache.victim_loop
  apply loop.spec_decr_nat (fun x : Std.Usize × Std.Usize => N.val - x.2.val)
    (fun x => x.1.val < N.val ∧ ∀ j < x.2.val, j < N.val → storedAt c x.1.val ≤ storedAt c j)
  · rintro ⟨best, i⟩ ⟨hb, hinv⟩
    dsimp only at hb hinv ⊢
    unfold cache.FixedGroupCache.victim_loop.body
    by_cases hlt : i < N
    swap
    · rw [ite_of_neg hlt, WP.spec_ok]
      exact ⟨hb, fun j hj => hinv j (by scalar_tac) hj⟩
    rw [ite_of_pos hlt]
    have hi : i.val < N.val := by scalar_tac
    step with stored_spec c i hi as ⟨a, ha⟩
    step with stored_spec c best hb as ⟨b, hb'⟩
    by_cases hab : a < b
    · have : a.val < b.val := by scalar_tac
      simp only [hab, ite_true, bind_ok]
      step as ⟨i1, hi1⟩
      refine ⟨hi, fun j hj hjN => ?_, by omega⟩
      by_cases hji : j = i.val
      · rw [hji]
      · have := hinv j (by omega) hjN; omega
    · have : b.val ≤ a.val := by scalar_tac
      simp only [hab, ite_false, bind_ok]
      step as ⟨i1, hi1⟩
      refine ⟨hb, fun j hj hjN => ?_, by omega⟩
      by_cases hji : j = i.val
      · rw [hji]; omega
      · exact hinv j (by omega) hjN
  · exact ⟨by simpa using hN, fun j hj _ => by
      have : j = 0 := by simpa using hj
      subst this; simp⟩

/-- `get` returns the group the cache has for `server`, and `None` when it has none. -/
theorem get_spec {c : cache.FixedGroupCache N} (hc : Valid c) (server : Slice Std.U8) :
    cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.get c server ⦃ r =>
      ∀ g, r = some g ↔ Holds c server.val g ⦄ := by
  unfold cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.get
  step with find_spec (fun i e h => (hc.entry i e h).1) server as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      tls_client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      WP.spec_ok]
    intro g
    exact ⟨fun h => by simp at h, fun ⟨i, e, he, hn, _⟩ => absurd hn (hr i e he)⟩
  | some i =>
    obtain ⟨e, he, hn⟩ := hr
    have hi : i.val < c.entries.val.length := by rw [c.entries.property]; exact at_lt he
    simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    step as ⟨o, ho⟩
    have : o = some e := by
      have h2 := he
      rw [At, List.getElem?_eq_getElem hi, Option.some.injEq] at h2
      rw [ho, ← h2]
    subst this
    simp only [tls_client.core.option.Option.as_ref, bind_ok, WP.spec_ok]
    intro g
    constructor
    · intro h; exact ⟨i.val, e, he, hn, by simpa using h⟩
    · rintro ⟨j, f, hf, hfn, hg⟩
      have hji := hc.distinct _ _ _ _ he hf (hn.trans hfn.symm)
      subst hji
      have : f = e := by rw [At] at he hf; rw [he] at hf; simpa using hf.symm
      rw [← hg, this]

/-- A name too long to be a DNS name is not remembered, and a cache with no slot keeps nothing. -/
theorem put_refused (c : cache.FixedGroupCache N) (server : Slice Std.U8) (g : group.NamedGroup)
    (h : N.val = 0 ∨ 253 < server.val.length) :
    cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.put c server g = ok c := by
  unfold cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.put
  by_cases hN : N = 0#usize
  · rw [ite_of_pos hN]
  · rw [ite_of_neg hN]
    have : 253 < server.val.length := h.resolve_left (fun h0 => hN (by scalar_tac))
    rw [ite_of_pos (show Slice.len server > cache.MAX_NAME_LEN from by
      simp only [cache.MAX_NAME_LEN]; scalar_tac)]

/-- After `put`, `server` has the group `g`. Another server has a group only if it had it before,
and keeps it unless it was stored no later than any other, `server` had no slot and none was
free. -/
theorem put_spec {c : cache.FixedGroupCache N} (hc : Valid c) (server : Slice Std.U8)
    (g : group.NamedGroup) (hN : 0 < N.val) (hs : server.val.length ≤ 253)
    (hclock : c.clock.val < Std.U64.max) :
    cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.put c server g ⦃ c' =>
      Valid c' ∧ c'.clock.val = c.clock.val + 1 ∧
      (∀ g', Holds c' server.val g' ↔ g' = g) ∧
      ∀ other g', other ≠ server.val →
        (Holds c' other g' → Holds c other g') ∧
        (Holds c other g' → Holds c' other g' ∨
          ((∀ i e, At c i e → nameOf e ≠ server.val) ∧
            ∃ i e, At c i e ∧ nameOf e = other ∧
              ∀ j < N.val, ∃ f, At c j f ∧ e.used.val ≤ f.used.val)) ⦄ := by
  unfold cache.FixedGroupCache.Insts.Tls_clientCacheGroupCache.put
  rw [ite_of_neg (show ¬ N = 0#usize from fun h => by subst h; simp at hN)]
  rw [ite_of_neg (show ¬ Slice.len server > cache.MAX_NAME_LEN from by
    simp only [cache.MAX_NAME_LEN]; scalar_tac)]
  step as ⟨i1, hi1⟩
  step with find_spec (c := { c with clock := i1 }) (fun i e h => (hc.entry i e h).1) server
    as ⟨o, ho⟩
  -- The slot: the server's own, or the victim.
  apply WP.spec_bind (Pₘ := fun v : Std.Usize => v.val < N.val ∧
    ((∃ e, At c v.val e ∧ nameOf e = server.val) ∨
      ((∀ i e, At c i e → nameOf e ≠ server.val) ∧ ∀ j < N.val, storedAt c v.val ≤ storedAt c j)))
  · cases o with
    | none =>
      apply WP.spec_mono (victim_spec { c with clock := i1 } hN)
      rintro v ⟨hv, hmin⟩
      exact ⟨hv, .inr ⟨ho, hmin⟩⟩
    | some i =>
      obtain ⟨e, he, hn⟩ := ho
      rw [WP.spec_ok]
      exact ⟨at_lt he, .inl ⟨e, he, hn⟩⟩
  rintro v ⟨hv, hslot⟩
  generalize Array.repeat 253#usize 0#u8 = z
  have hz : z.val.length = 253 := z.property
  step with Array.index_mut_SliceIndexRangeToUsizeSlice z
    { «end» := Slice.len server } (by simpa using hs) as ⟨s, back, hs1, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s server as ⟨s1, hs1'⟩
  have hvl : v.val < c.entries.val.length := by rw [c.entries.property]; exact hv
  step as ⟨a, ha⟩
  have hname : (back s1).val.take server.val.length = server.val := by
    rw [hback, hs1']
    have := take_setSlice z.val server.val 0 [] rfl (by rw [hz]; simpa using hs)
    simpa using this
  generalize hnew : ({ «name» := back s1, len := Slice.len server, group := g, used := i1 } :
    cache.Entry) = new at ha ⊢
  have hn : nameOf new = server.val := by rw [← hnew]; simpa [nameOf] using hname
  have hg : new.group = g := by rw [← hnew]
  have hat : ∀ i e, At ({ entries := a, clock := i1 } : cache.FixedGroupCache N) i e ↔
      (i = v.val ∧ e = new) ∨ (i ≠ v.val ∧ At c i e) := by
    intro i e
    simp only [At, ha, Array.set_val_eq]
    by_cases h : i = v.val
    · subst h; simp [List.getElem?_set_self hvl, eq_comm]
    · simp [List.getElem?_set_ne (Ne.symm h), h]
  -- No other slot has the server's name.
  have hno : ∀ i e, i ≠ v.val → At c i e → nameOf e ≠ server.val := by
    intro i e hi he hne
    rcases hslot with ⟨f, hf, hfn⟩ | ⟨hnone, _⟩
    · exact hi (hc.distinct _ _ _ _ he hf (hne.trans hfn.symm))
    · exact hnone i e he hne
  refine ⟨⟨?_, ?_⟩, hi1, ?_, ?_⟩
  · intro i e h
    rcases (hat i e).mp h with ⟨_, rfl⟩ | ⟨_, h⟩
    · rw [← hnew]; exact ⟨by simpa using hs, by simp only; omega, le_refl _⟩
    · obtain ⟨h1, h2, h3⟩ := hc.entry i e h
      exact ⟨h1, h2, by simp only; omega⟩
  · intro i j e f h h' heq
    rcases (hat i e).mp h with ⟨hi, rfl⟩ | ⟨hi, h⟩ <;> rcases (hat j f).mp h' with ⟨hj, rfl⟩ | ⟨hj, h'⟩
    · rw [hi, hj]
    · exact absurd (heq.symm.trans hn) (hno j f hj h')
    · exact absurd (heq.trans hn) (hno i e hi h)
    · exact hc.distinct _ _ _ _ h h' heq
  · intro g'
    constructor
    · rintro ⟨i, e, h, hne, rfl⟩
      rcases (hat i e).mp h with ⟨_, rfl⟩ | ⟨hi, h⟩
      · exact hg
      · exact absurd hne (hno i e hi h)
    · rintro rfl; exact ⟨v.val, new, (hat _ _).mpr (.inl ⟨rfl, rfl⟩), hn, hg⟩
  · intro other g' hother
    constructor
    · rintro ⟨i, e, h, hne, hge⟩
      rcases (hat i e).mp h with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact absurd (hne.symm.trans hn) hother
      · exact ⟨i, e, h, hne, hge⟩
    · rintro ⟨i, e, h, hne, hge⟩
      by_cases hi : i = v.val
      · subst hi
        rcases hslot with ⟨f, hf, hfn⟩ | ⟨hnone, hmin⟩
        · have : f = e := by rw [At] at h hf; rw [h] at hf; simpa using hf.symm
          exact absurd (hne.symm.trans (this ▸ hfn)) hother
        · refine .inr ⟨hnone, v.val, e, h, hne, fun j hj => ?_⟩
          have hm := hmin j hj
          have hu := (hc.entry _ _ h).2.1
          have hse : storedAt c v.val = e.used.val := by
            have h2 := h; rw [At] at h2; simp [storedAt, h2]
          have hjl : j < c.entries.val.length := by rw [c.entries.property]; exact hj
          rw [hse] at hm
          cases hf : c.entries.val[j]'hjl with
          | none => simp [storedAt, List.getElem?_eq_getElem hjl, hf] at hm; omega
          | some f =>
            refine ⟨f, by rw [At, List.getElem?_eq_getElem hjl, hf], ?_⟩
            simpa [storedAt, List.getElem?_eq_getElem hjl, hf] using hm
      · exact .inl ⟨i, e, (hat i e).mpr (.inr ⟨hi, h⟩), hne, hge⟩

end TlsClient.CacheP
