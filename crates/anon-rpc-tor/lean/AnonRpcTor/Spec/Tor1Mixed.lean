/-
A client's stack of mixed layers: tor1 hops (tor-spec's relay cell crypto, `Spec.Crypt`) and CGO
hops (proposal 359, "Counter Galois Onion"); each hop's relay crypto is the one its circuit
extension negotiated, so the client holds the two kinds side by side.

A CGO hop's state and its three client operations are parameters (`CgoOps`): `orig`, the
proposal's encryption at the hop a cell is for (`EncOp` at the destination, which also returns
the hop's tag), `mid`, the layer each CGO hop before the destination adds, and `dec`, the
client's inbound decryption at a hop (`DEC_OP`), which recognizes the cell or passes it on.
`Spec.Cgo` defines them from the proposal; this file only composes them with tor1's.

- `wrapM`: the origin of a cell for hop `k` originates it at hop `k` (tor1: seal with the
  running digest and encrypt; CGO: `orig`), then each hop `k - 1`, …, `0` adds its layer
  (tor1: its stream cipher; CGO: `mid`). tor-spec `routing-relay-cells.md`,
  `#routing-from-the-origin`.
- `peelM`: the client decrypts with hops `0`, `1`, … in order and stops at the first that
  recognizes the cell (tor1: `recognize` after its stream cipher; CGO: `dec`).
  `#routing-to-the-origin`.

With no CGO hop they are `wrap` and `peel` (`wrapM_tor1`, `peelM_tor1`).
-/
import AnonRpcTor.Spec.Tor1Stack

namespace AnonRpcTor.Spec.Tor1

/-- The client operations of a CGO hop whose state is `S`; octets are numbers. -/
structure CgoOps (S : Type) where
  /-- Encrypting a cell at the hop it is for: the hop's tag, the cell and the new state. -/
  orig : S → Nat → List Nat → List Nat × List Nat × S
  /-- The layer a hop before the destination adds: the cell and the new state. -/
  mid : S → Nat → List Nat → List Nat × S
  /-- Decrypting an inbound cell: the tag when the hop recognizes it, the cell and the new
  state. -/
  dec : S → Nat → List Nat → Option (List Nat) × List Nat × S

/-- One hop of a mixed stack. -/
inductive MLayer (S : Type) where
  | tor1 (L : Layer)
  | cgo (s : S)

/-- A hop's tag: tor1's digest or CGO's tag. -/
inductive MTag where
  | digest (t : List Nat)
  | cgo (t : List Nat)

namespace MLayer

variable {S : Type}

def isCgo : MLayer S → Bool
  | tor1 _ => false
  | cgo _ => true

/-- Adding the layer of a hop before the destination. -/
def midStep (ops : CgoOps S) (ad : Nat) : MLayer S → List Nat → List Nat × MLayer S
  | tor1 L, b => ((L.forward.stream.apply b).1,
      tor1 { L with forward := { L.forward with stream := (L.forward.stream.apply b).2 } })
  | cgo s, b => ((ops.mid s ad b).1, cgo (ops.mid s ad b).2)

/-- Originating at the destination hop. -/
def origStep (ops : CgoOps S) (ad : Nat) : MLayer S → List Nat → MTag × List Nat × MLayer S
  | tor1 L, b =>
    ((.digest (sealBody L.forward.running b).1),
      (L.forward.stream.apply (sealBody L.forward.running b).2.1).1,
      tor1 { L with forward := (Hop.mk (L.forward.stream.apply (sealBody L.forward.running b).2.1).2
        (sealBody L.forward.running b).2.2) })
  | cgo s, b => (.cgo (ops.orig s ad b).1, (ops.orig s ad b).2.1, cgo (ops.orig s ad b).2.2)

/-- One hop's inbound step. -/
def decStep (ops : CgoOps S) (ad : Nat) : MLayer S → List Nat → Option MTag × List Nat × MLayer S
  | tor1 L, b =>
    ((recognize L.backward.running (L.backward.stream.apply b).1).1.map .digest,
      (L.backward.stream.apply b).1,
      tor1 { L with backward := (Hop.mk (L.backward.stream.apply b).2
        (recognize L.backward.running (L.backward.stream.apply b).1).2) })
  | cgo s, b => ((ops.dec s ad b).1.map .cgo, (ops.dec s ad b).2.1, cgo (ops.dec s ad b).2.2)

end MLayer

variable {S : Type}

/-- Originating a cell for hop `k` of a mixed stack; `none` when there is no hop `k`. -/
def wrapM (ops : CgoOps S) (ad : Nat) :
    List (MLayer S) → Nat → List Nat → Option (MTag × List Nat × List (MLayer S))
  | [], _, _ => none
  | h :: hs, 0, b => some ((h.origStep ops ad b).1, (h.origStep ops ad b).2.1,
      (h.origStep ops ad b).2.2 :: hs)
  | h :: hs, k + 1, b =>
    match wrapM ops ad hs k b with
    | none => none
    | some (tag, b1, hs') => some (tag, (h.midStep ops ad b1).1, (h.midStep ops ad b1).2 :: hs')

/-- Receiving a cell through a mixed stack: the first hop that recognizes it and its tag, the
body as the last hop to decrypt it left it, and the new states. -/
def peelM (ops : CgoOps S) (ad : Nat) :
    List (MLayer S) → List Nat → Option (Nat × MTag) × List Nat × List (MLayer S)
  | [], b => (none, b, [])
  | h :: hs, b =>
    match (h.decStep ops ad b).1 with
    | some t => (some (0, t), (h.decStep ops ad b).2.1, (h.decStep ops ad b).2.2 :: hs)
    | none =>
      ((peelM ops ad hs (h.decStep ops ad b).2.1).1.map (fun p => (p.1 + 1, p.2)),
        (peelM ops ad hs (h.decStep ops ad b).2.1).2.1,
        (h.decStep ops ad b).2.2 :: (peelM ops ad hs (h.decStep ops ad b).2.1).2.2)

/-- The tor1 hops of a mixed stack, in order. -/
def tor1s : List (MLayer S) → List Layer
  | [] => []
  | .tor1 L :: hs => L :: tor1s hs
  | .cgo _ :: hs => tor1s hs

/-- The CGO hops of a mixed stack, in order. -/
def cgos : List (MLayer S) → List S
  | [] => []
  | .tor1 _ :: hs => cgos hs
  | .cgo s :: hs => s :: cgos hs

/-- The mask of a stack's CGO hops: bit `i` is set when hop `i` is a CGO hop. -/
def maskOf : List (MLayer S) → Nat
  | [] => 0
  | h :: hs => (if h.isCgo then 1 else 0) + 2 * maskOf hs

/-- A stack of tor1 hops only. -/
def allTor1 (Ls : List Layer) : List (MLayer S) := Ls.map .tor1

@[simp] theorem zipWith_forward_self {α : Type} (f : Layer → α) (Ls : List Layer) :
    List.zipWith (fun L h => f { L with forward := h }) Ls (Ls.map (·.forward)) = Ls.map f := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

@[simp] theorem zipWith_backward_self {α : Type} (f : Layer → α) (Ls : List Layer) :
    List.zipWith (fun L h => f { L with backward := h }) Ls (Ls.map (·.backward)) = Ls.map f := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem wrapM_tor1 (ops : CgoOps S) (ad : Nat) (Ls : List Layer) (k : Nat) (b : List Nat) :
    wrapM ops ad (allTor1 Ls) k b =
      (wrap (Ls.map (·.forward)) k b).map fun r =>
        (.digest r.1, r.2.1, allTor1 (List.zipWith (fun L h => { L with forward := h }) Ls r.2.2)) := by
  induction Ls generalizing k with
  | nil => simp [allTor1, wrapM, wrap]
  | cons L Ls ih =>
    cases k with
    | zero => simp [allTor1, wrapM, wrap, MLayer.origStep]
    | succ k =>
      have := ih k
      simp only [allTor1] at this
      simp only [allTor1, List.map_cons, wrapM, wrap, this]
      cases wrap (Ls.map (·.forward)) k b with
      | none => rfl
      | some v => simp [MLayer.midStep]

theorem peelM_tor1 (ops : CgoOps S) (ad : Nat) (Ls : List Layer) (b : List Nat) :
    peelM ops ad (allTor1 Ls) b =
      ((peel (Ls.map (·.backward)) b).1.map (fun p => (p.1, MTag.digest p.2)),
        (peel (Ls.map (·.backward)) b).2.1,
        allTor1 (List.zipWith (fun L h => { L with backward := h }) Ls (peel (Ls.map (·.backward)) b).2.2)) := by
  induction Ls generalizing b with
  | nil => simp [allTor1, peelM, peel]
  | cons L Ls ih =>
    have := ih (L.backward.stream.apply b).1
    simp only [allTor1] at this
    simp only [allTor1, List.map_cons, peelM, peel_cons, MLayer.decStep]
    cases hr : recognize L.backward.running (L.backward.stream.apply b).1 with
    | mk o r =>
      cases o with
      | some t => simp
      | none =>
        have hs := recognize_snd L.backward.running (L.backward.stream.apply b).1
        rw [hr] at hs
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs
        simp only [Option.map_none, this]
        simp [Option.map_map, Function.comp_def, hs]

/-! ## The forms the code's loops compute -/

/-- Hops `n - 1`, …, `0` each adding their layer in that order, as `encrypt`'s loop runs them:
the body and the new states. -/
def midDown (ops : CgoOps S) (ad : Nat) (hops : List (MLayer S)) : Nat → List Nat →
    List Nat × List (MLayer S)
  | 0, b => (b, hops)
  | n + 1, b =>
    match hops[n]? with
    | none => (b, hops)
    | some h => midDown ops ad (hops.set n (h.midStep ops ad b).2) n (h.midStep ops ad b).1

theorem midDown_cons (ops : CgoOps S) (ad : Nat) (h : MLayer S) (hs : List (MLayer S)) (n : Nat)
    (hn : n ≤ hs.length) (b : List Nat) :
    midDown ops ad (h :: hs) (n + 1) b =
      ((h.midStep ops ad (midDown ops ad hs n b).1).1,
        (h.midStep ops ad (midDown ops ad hs n b).1).2 :: (midDown ops ad hs n b).2) := by
  induction n generalizing hs b with
  | zero => simp [midDown]
  | succ n ih =>
    have hn' : n < hs.length := by omega
    rw [midDown]
    simp only [List.length_cons, Nat.add_lt_add_iff_right, hn', List.getElem?_eq_getElem,
      List.getElem?_cons_succ, List.set_cons_succ]
    rw [ih _ (by simp; omega)]
    simp [midDown, hn']

/-- `wrapM` in the form the code computes: the destination hop originates, then hops `k - 1`
down to `0` add their layers. -/
theorem wrapM_eq (ops : CgoOps S) (ad : Nat) (hops : List (MLayer S)) (k : Nat) (b : List Nat) :
    wrapM ops ad hops k b = (hops[k]?).map fun h =>
      ((h.origStep ops ad b).1,
        midDown ops ad (hops.set k (h.origStep ops ad b).2.2) k (h.origStep ops ad b).2.1) := by
  induction hops generalizing k with
  | nil => simp [wrapM]
  | cons x xs ih =>
    cases k with
    | zero => simp [wrapM, midDown]
    | succ k =>
      simp only [wrapM, ih, List.getElem?_cons_succ]
      cases hk : xs[k]? with
      | none => rfl
      | some h =>
        have hkl : k < xs.length := by
          rcases List.getElem?_eq_some_iff.mp hk with ⟨h1, _⟩; exact h1
        simp only [Option.map_some, List.set_cons_succ]
        rw [midDown_cons _ _ _ _ _ (by simp; omega)]

theorem peelM_cons (ops : CgoOps S) (ad : Nat) (h : MLayer S) (hs : List (MLayer S)) (b : List Nat) :
    peelM ops ad (h :: hs) b =
      match (h.decStep ops ad b).1 with
      | some t => (some (0, t), (h.decStep ops ad b).2.1, (h.decStep ops ad b).2.2 :: hs)
      | none =>
        ((peelM ops ad hs (h.decStep ops ad b).2.1).1.map (fun p => (p.1 + 1, p.2)),
          (peelM ops ad hs (h.decStep ops ad b).2.1).2.1,
          (h.decStep ops ad b).2.2 :: (peelM ops ad hs (h.decStep ops ad b).2.1).2.2) := rfl

/-! ## Where a hop sits among the tor1 and the CGO hops -/

@[simp] theorem tor1s_append (a b : List (MLayer S)) : tor1s (a ++ b) = tor1s a ++ tor1s b := by
  induction a with
  | nil => rfl
  | cons h t ih => cases h <;> simp [tor1s, ih]

@[simp] theorem cgos_append (a b : List (MLayer S)) : cgos (a ++ b) = cgos a ++ cgos b := by
  induction a with
  | nil => rfl
  | cons h t ih => cases h <;> simp [cgos, ih]

theorem tor1s_getElem {hops : List (MLayer S)} {j : Nat} {L : Layer} (hj : hops[j]? = some (.tor1 L)) :
    (tor1s hops)[(tor1s (hops.take j)).length]? = some L := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [tor1s]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [tor1s, ih hj]

theorem cgos_getElem {hops : List (MLayer S)} {j : Nat} {s : S} (hj : hops[j]? = some (.cgo s)) :
    (cgos hops)[(cgos (hops.take j)).length]? = some s := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [cgos]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [cgos, ih hj]

theorem tor1s_set_tor1 {hops : List (MLayer S)} {j : Nat} {L : Layer} (hj : hops[j]? = some (.tor1 L))
    (L' : Layer) : tor1s (hops.set j (.tor1 L')) = (tor1s hops).set (tor1s (hops.take j)).length L' := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [tor1s]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [tor1s, ih hj]

theorem cgos_set_tor1 {hops : List (MLayer S)} {j : Nat} {L : Layer} (hj : hops[j]? = some (.tor1 L))
    (L' : Layer) : cgos (hops.set j (.tor1 L')) = cgos hops := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [cgos]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [cgos, ih hj]

theorem cgos_set_cgo {hops : List (MLayer S)} {j : Nat} {s : S} (hj : hops[j]? = some (.cgo s))
    (s' : S) : cgos (hops.set j (.cgo s')) = (cgos hops).set (cgos (hops.take j)).length s' := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [cgos]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [cgos, ih hj]

theorem tor1s_set_cgo {hops : List (MLayer S)} {j : Nat} {s : S} (hj : hops[j]? = some (.cgo s))
    (s' : S) : tor1s (hops.set j (.cgo s')) = tor1s hops := by
  induction hops generalizing j with
  | nil => simp at hj
  | cons h t ih =>
    cases j with
    | zero => simp at hj; subst hj; simp [tor1s]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases h <;> simp [tor1s, ih hj]

theorem maskOf_testBit (hops : List (MLayer S)) (j : Nat) :
    (maskOf hops).testBit j = ((hops[j]?).map MLayer.isCgo).getD false := by
  induction hops generalizing j with
  | nil => simp [maskOf]
  | cons h t ih =>
    cases j with
    | zero => cases h <;> simp [maskOf, MLayer.isCgo, Nat.testBit_zero] <;> omega
    | succ j =>
      rw [List.getElem?_cons_succ, ← ih j, maskOf, Nat.testBit_succ]
      congr 1
      split <;> omega

theorem maskOf_lt (hops : List (MLayer S)) : maskOf hops < 2 ^ hops.length := by
  induction hops with
  | nil => simp [maskOf]
  | cons h t ih =>
    simp only [maskOf, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem maskOf_set (hops : List (MLayer S)) (j : Nat) (h : MLayer S)
    (hk : ∀ x, hops[j]? = some x → x.isCgo = h.isCgo) : maskOf (hops.set j h) = maskOf hops := by
  induction hops generalizing j with
  | nil => simp
  | cons x t ih =>
    cases j with
    | zero => simp [maskOf, hk x rfl]
    | succ j => simp [maskOf, ih j (fun y hy => hk y (by simpa using hy))]

theorem maskOf_eq_zero (hops : List (MLayer S)) (h : maskOf hops = 0) :
    hops = allTor1 (tor1s hops) := by
  induction hops with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | tor1 L =>
      have h' : maskOf t = 0 := by simp [maskOf, MLayer.isCgo] at h; omega
      have := ih h'
      simp only [tor1s, allTor1, List.map_cons, List.cons.injEq, true_and]
      exact this
    | cgo s => simp [maskOf, MLayer.isCgo] at h

@[simp] theorem midStep_isCgo (ops : CgoOps S) (ad : Nat) (h : MLayer S) (b : List Nat) :
    (h.midStep ops ad b).2.isCgo = h.isCgo := by cases h <;> rfl

@[simp] theorem origStep_isCgo (ops : CgoOps S) (ad : Nat) (h : MLayer S) (b : List Nat) :
    (h.origStep ops ad b).2.2.isCgo = h.isCgo := by cases h <;> rfl

@[simp] theorem decStep_isCgo (ops : CgoOps S) (ad : Nat) (h : MLayer S) (b : List Nat) :
    (h.decStep ops ad b).2.2.isCgo = h.isCgo := by cases h <;> rfl

end AnonRpcTor.Spec.Tor1
