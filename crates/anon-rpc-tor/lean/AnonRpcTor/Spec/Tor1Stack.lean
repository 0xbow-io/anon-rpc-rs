/-
The client's whole tor1 stack, from tor-spec, in the closed forms the theorems about
`ClientCrypt::encrypt` and `decrypt` state. `Spec.Crypt` defines one hop's sealing and recognizing
and the recursive `wrap` and `peel`; this file says what they compute, hop by hop.

- "Routing relay cells" (`routing-relay-cells.md`, `#routing-from-the-origin`): the origin of a
  cell for hop `k` (from 0) seals it at hop `k` ("Relay cells", `relay-cells.md`,
  `#digest-field`: `Recognized` zeroed, the body with a zero `Digest` field added to hop `k`'s
  running digest, the digest's first four octets in the field), then encrypts it with the stream
  cipher of hops `k`, `k - 1`, …, `0` in that order (`downThrough`). Hop `k`'s cipher and
  running digest advance, each hop before it advances its cipher only, and the hops after it don't
  change (`advancedTo`): `wrap_eq`.
- `#routing-to-the-origin`: the client decrypts a cell with hops `0`, `1`, … in order and stops
  at the first hop that recognizes it, a zero `Recognized` field and four `Digest` octets that
  match the running digest of the body with that field zeroed (`recognize_fst_eq_some`). The
  result is that hop and its digest exactly when no hop before it recognizes the body it
  decrypted (`peel_fst_eq_some`); the recognizing hop's running digest takes the body, every hop
  up to it advances its cipher, and the hops after it don't change (`peel_found`). When no hop
  recognizes the cell, every hop advances its cipher and no running digest changes (`peel_none`).
-/
import AnonRpcTor.Spec.Crypt

namespace AnonRpcTor.Spec.Tor1

/-- A hop whose stream cipher has used `n` more octets. -/
def Hop.adv (n : Nat) (h : Hop) : Hop :=
  { h with stream := { h.stream with pos := h.stream.pos + n } }

/-- The body after the stream ciphers of hops `n - 1`, …, `0` of `hops`, in that order, each
encrypt it. -/
def downThrough : List Hop → Nat → List Nat → List Nat
  | _, 0, b => b
  | [], _ + 1, b => b
  | h :: hs, n + 1, b => (h.stream.apply (downThrough hs n b)).1

/-- The states after a cell of `n` octets passed hops `0` to `k`: each advances its cipher by
`n` octets, hop `k` takes the running digest `r`, and the hops after `k` keep their states. -/
def advancedTo : List Hop → Nat → Nat → Running → List Hop
  | [], _, _, _ => []
  | h :: hs, 0, n, r => { Hop.adv n h with running := r } :: hs
  | h :: hs, k + 1, n, r => Hop.adv n h :: advancedTo hs k n r

/-- The body as hop `j` of `hops` leaves it after hops `0` to `j` decrypt it in order. -/
def decryptAt : List Hop → List Nat → Nat → List Nat
  | [], b, _ => b
  | h :: _, b, 0 => (h.stream.apply b).1
  | h :: hs, b, j + 1 => decryptAt hs (h.stream.apply b).1 j

/-- The body after every hop of `hops` decrypts it in order. -/
def decryptAll : List Hop → List Nat → List Nat
  | [], b => b
  | h :: hs, b => decryptAll hs (h.stream.apply b).1

/-- Whether hop `j` recognizes the body it decrypts, and with which digest, when hops `0` to
`j - 1` decrypted it before. `none` past the last hop. -/
def recogAt : List Hop → List Nat → Nat → Option (List Nat)
  | [], _, _ => none
  | h :: _, b, 0 => (recognize h.running (h.stream.apply b).1).1
  | h :: hs, b, j + 1 => recogAt hs (h.stream.apply b).1 j

theorem stream_apply_snd (s : Stream) (b : List Nat) :
    (s.apply b).2 = { s with pos := s.pos + b.length } := rfl

@[simp] theorem stream_apply_fst_length (s : Stream) (b : List Nat) :
    (s.apply b).1.length = b.length := xorFrom_length _ _ _

@[simp] theorem downThrough_length (hops : List Hop) (n : Nat) (b : List Nat) :
    (downThrough hops n b).length = b.length := by
  induction hops generalizing n with
  | nil => cases n <;> rfl
  | cons h hs ih => cases n <;> simp [downThrough, ih]

/-- A hop recognizes a body exactly when its `Recognized` field is zero and its `Digest` field
is the first four octets of the running digest after the body with that field zeroed; the
digest is then that running digest's. -/
theorem recognize_fst_eq_some (r : Running) (b t : List Nat) :
    (recognize r b).1 = some t ↔
      recognizedField b = [0, 0] ∧ digestField b = ((r.add (clearDigest b)).digest).take 4 ∧
        t = (r.add (clearDigest b)).digest := by
  unfold recognize
  by_cases h1 : recognizedField b = [0, 0] <;>
    by_cases h2 : digestField b = ((r.add (clearDigest b)).digest).take 4 <;>
    simp [h1, h2, eq_comm]

/-- A body is recognized only with the running digest after it, and an unrecognized one leaves
the running digest as it was. -/
theorem recognize_snd (r : Running) (b : List Nat) :
    (recognize r b).2 =
      if (recognize r b).1.isSome then r.add (clearDigest b) else r := by
  unfold recognize
  by_cases h1 : recognizedField b = [0, 0] <;>
    by_cases h2 : digestField b = ((r.add (clearDigest b)).digest).take 4 <;>
    simp [h1, h2]

/-- `wrap` in closed form: hop `k` seals the body, hops `k` to `0` encrypt it in that order,
and the states advance as `advancedTo` says; `none` when there is no hop `k`. -/
theorem wrap_eq (hops : List Hop) (k : Nat) (b : List Nat) :
    wrap hops k b = match hops[k]? with
      | none => none
      | some hk =>
        some ((sealBody hk.running b).1, downThrough hops (k + 1) (sealBody hk.running b).2.1,
          advancedTo hops k (sealBody hk.running b).2.1.length (sealBody hk.running b).2.2) := by
  induction hops generalizing k with
  | nil => simp [wrap]
  | cons h hs ih =>
    cases k with
    | zero =>
      simp [wrap, downThrough, advancedTo, Hop.adv, stream_apply_snd]
    | succ k =>
      simp only [wrap, ih, List.getElem?_cons_succ]
      cases hs[k]? with
      | none => rfl
      | some hk =>
        simp [downThrough, advancedTo, Hop.adv, stream_apply_snd]

theorem recogAt_length {hops : List Hop} {b : List Nat} {j : Nat} (h : hops.length ≤ j) :
    recogAt hops b j = none := by
  induction hops generalizing b j with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | zero => simp at h
    | succ j => exact ih (by simp at h; omega)

/-- `peel` finds hop `h` with digest `t` exactly when hop `h` recognizes the body it decrypts
with `t` and no hop before it recognizes its own. -/
theorem peel_fst_eq_some (hops : List Hop) (b : List Nat) (h : Nat) (t : List Nat) :
    (peel hops b).1 = some (h, t) ↔
      recogAt hops b h = some t ∧ ∀ j < h, recogAt hops b j = none := by
  induction hops generalizing b h with
  | nil => simp [peel, recogAt]
  | cons x xs ih =>
    have e0 : recogAt (x :: xs) b 0 = (recognize x.running (x.stream.apply b).1).1 := rfl
    have es : ∀ j, recogAt (x :: xs) b (j + 1) = recogAt xs (x.stream.apply b).1 j := fun _ => rfl
    cases hr : recognize x.running (x.stream.apply b).1 with
    | mk o r =>
      have hp : (peel (x :: xs) b).1 = match o with
          | some t0 => some (0, t0)
          | none => (peel xs (x.stream.apply b).1).1.map (fun p => (p.1 + 1, p.2)) := by
        cases o <;> simp [peel, hr]
      rw [hp]
      rw [hr] at e0
      cases o with
      | some t0 =>
        cases h with
        | zero => simp [e0]
        | succ h =>
          constructor
          · intro hc; simp at hc
          · rintro ⟨_, h2⟩
            have := h2 0 (by omega)
            rw [e0] at this
            simp at this
      | none =>
        cases h with
        | zero =>
          constructor
          · intro hc
            obtain ⟨⟨i, t'⟩, _, hq⟩ := Option.map_eq_some_iff.mp hc
            simp at hq
          · rintro ⟨h1, _⟩
            rw [e0] at h1
            simp at h1
        | succ h =>
          rw [es]
          constructor
          · intro hc
            obtain ⟨⟨i, t'⟩, hp, hq⟩ := Option.map_eq_some_iff.mp hc
            simp only [Prod.mk.injEq] at hq
            obtain ⟨hi, rfl⟩ := hq
            have hi' : i = h := by omega
            subst hi'
            obtain ⟨h1, h2⟩ := (ih _ _).mp hp
            refine ⟨h1, fun j hj => ?_⟩
            cases j with
            | zero => rw [e0]
            | succ j => rw [es]; exact h2 j (by omega)
          · rintro ⟨h1, h2⟩
            have hp := (ih _ h).mpr ⟨h1, fun j hj => by
              have := h2 (j + 1) (by omega); rwa [es] at this⟩
            rw [hp]
            rfl

/-- The hop `peel` finds: the body is as that hop decrypted it, its running digest takes the
body, every hop up to it advances its cipher by the cell's length, and the rest keep their
states. -/
theorem peel_found {hops : List Hop} {b : List Nat} {h : Nat} {t : List Nat}
    (hh : recogAt hops b h = some t) (hb : ∀ j < h, recogAt hops b j = none) :
    ∃ hk, hops[h]? = some hk ∧
      peel hops b = (some (h, t), decryptAt hops b h,
        advancedTo hops h b.length (recognize hk.running (decryptAt hops b h)).2) := by
  induction hops generalizing b h with
  | nil => simp [recogAt] at hh
  | cons x xs ih =>
    cases h with
    | zero =>
      refine ⟨x, rfl, ?_⟩
      simp only [recogAt] at hh
      cases hr : recognize x.running (x.stream.apply b).1 with
      | mk o r =>
        rw [hr] at hh
        simp only at hh
        subst hh
        simp [peel, hr, decryptAt, advancedTo, Hop.adv, stream_apply_snd]
    | succ h =>
      have h0 := hb 0 (by omega)
      simp only [recogAt] at h0 hh
      obtain ⟨hk, hk1, hk2⟩ := ih hh (fun j hj => by
        have := hb (j + 1) (by omega); simpa [recogAt] using this)
      refine ⟨hk, by simpa using hk1, ?_⟩
      cases hr : recognize x.running (x.stream.apply b).1 with
      | mk o r =>
        rw [hr] at h0
        simp only at h0
        subst h0
        simp [peel, hr, hk2, decryptAt, advancedTo, Hop.adv, stream_apply_snd]

/-- No hop recognizes the cell: the body is as every hop decrypted it, every hop advances its
cipher by the cell's length and no running digest changes. -/
theorem peel_none {hops : List Hop} {b : List Nat}
    (hn : ∀ j, recogAt hops b j = none) :
    peel hops b = (none, decryptAll hops b, hops.map (Hop.adv b.length)) := by
  induction hops generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have h0 := hn 0
    simp only [recogAt] at h0
    cases hr : recognize x.running (x.stream.apply b).1 with
    | mk o r =>
      rw [hr] at h0
      simp only at h0
      subst h0
      have := ih (b := (x.stream.apply b).1) (fun j => by simpa [recogAt] using hn (j + 1))
      simp [peel, hr, this, decryptAll, Hop.adv, stream_apply_snd]

/-! ## The forms the code's loops compute -/

/-- The first `k` hops of `hops` with their ciphers advanced by `n` octets. -/
def advFirst (n : Nat) : Nat → List Hop → List Hop
  | 0, hs => hs
  | _ + 1, [] => []
  | k + 1, h :: hs => h.adv n :: advFirst n k hs

@[simp] theorem advFirst_length (n k : Nat) (hs : List Hop) : (advFirst n k hs).length = hs.length := by
  induction hs generalizing k with
  | nil => cases k <;> rfl
  | cons h hs ih => cases k <;> simp [advFirst, ih]

/-- Hops `n - 1` down to `0` encrypting is hop `n - 1` encrypting first. -/
theorem downThrough_succ (hs : List Hop) (n : Nat) (hn : n < hs.length) (b : List Nat) :
    downThrough hs (n + 1) b = downThrough hs n (hs[n].stream.apply b).1 := by
  induction hs generalizing n with
  | nil => simp at hn
  | cons h t ih =>
    cases n with
    | zero => simp [downThrough]
    | succ n =>
      simp only [List.length_cons] at hn
      simp only [downThrough, List.getElem_cons_succ]
      rw [ih n (by omega)]

/-- Hops `0` to `n - 1` don't see a change at hop `k ≥ n`. -/
theorem downThrough_set (hs : List Hop) (n k : Nat) (hk : n ≤ k) (x : Hop) (b : List Nat) :
    downThrough (hs.set k x) n b = downThrough hs n b := by
  induction hs generalizing n k with
  | nil => simp
  | cons h t ih =>
    cases n with
    | zero => simp [downThrough]
    | succ n =>
      cases k with
      | zero => omega
      | succ k => simp only [List.set_cons_succ, downThrough, ih n k (by omega)]

theorem advFirst_set_succ (m n : Nat) (hs : List Hop) (hn : n < hs.length) :
    advFirst m n (hs.set n (hs[n].adv m)) = advFirst m (n + 1) hs := by
  induction hs generalizing n with
  | nil => simp at hn
  | cons h t ih =>
    cases n with
    | zero => simp [advFirst]
    | succ n =>
      simp only [List.length_cons] at hn
      simp only [List.set_cons_succ, advFirst, List.getElem_cons_succ, ih n (by omega)]

/-- `advancedTo` is the hop's own update, then the hops before it advanced. -/
theorem advancedTo_eq (hops : List Hop) (k n : Nat) (hk : k < hops.length) (r : Running) :
    advancedTo hops k n r = advFirst n k (hops.set k { hops[k].adv n with running := r }) := by
  induction hops generalizing k with
  | nil => simp at hk
  | cons h t ih =>
    cases k with
    | zero => simp [advancedTo, advFirst]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [advancedTo, List.set_cons_succ, advFirst, List.getElem_cons_succ, ih k (by omega)]

/-- `peel` from hop `j` on: the hop it finds, counted from `j`. -/
theorem peel_cons (h : Hop) (hs : List Hop) (b : List Nat) :
    peel (h :: hs) b =
      match recognize h.running (h.stream.apply b).1 with
      | (some t, r) => (some (0, t), (h.stream.apply b).1, { stream := (h.stream.apply b).2, running := r } :: hs)
      | (none, _) =>
        ((peel hs (h.stream.apply b).1).1.map (fun p => (p.1 + 1, p.2)),
          (peel hs (h.stream.apply b).1).2.1,
          { h with stream := (h.stream.apply b).2 } :: (peel hs (h.stream.apply b).1).2.2) := rfl

end AnonRpcTor.Spec.Tor1
