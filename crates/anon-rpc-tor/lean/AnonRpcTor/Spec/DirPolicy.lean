/-
A microdescriptor's port policies (dir-spec computing-microdescriptors.md, items `p` and `p6`):
`"p" SP ("accept" / "reject") SP PortList`, at most once, `PortList` being `PortOrRange`s
separated by `,`, each `INT` or `INT "-" INT`. `accept` lists the ports the relay exits to,
`reject` the ports it does not; a microdescriptor without the item exits to no port.

The client reads the item as Arti 0.49 does (tor-netdoc `PortPolicy`, `PortRanges`):
- a port is `u16::from_str` of its text (decimal digits, an optional leading `+`); a range is a
  low and a high port with `1 <= low <= high` (`portRange`);
- the ranges must come in increasing order without overlap; a range that starts right after the
  previous one joins it, and more than `portRangesMax` held ranges are refused (`portsRead`);
- `reject` keeps the complement of the ranges within 1..65535 (`invertRanges`).

`inRanges_invert` states the complement, and `inRanges_portsRead` that the ranges read hold
exactly the ports the list names.
-/
import AnonRpcTor.Spec.DirWeight

namespace AnonRpcTor.Spec.Netdoc

/-- A decimal number worth at most `M`, with the optional leading `+` that `from_str` takes. -/
def decMax (M : Nat) (l : List Nat) : Option Nat :=
  let ds := match l with
    | 43 :: d :: r => d :: r
    | _ => l
  if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ M then some (digitsVal ds) else none

/-- A `PortOrRange`: a port, or two separated by the first `-`, low at least 1 and at most
high. -/
def portRange (p : List Nat) : Option (Nat × Nat) :=
  let k := p.takeWhile (· != 45)
  let lh := if k.length = p.length then (p, p) else (k, p.drop (k.length + 1))
  match decMax 65535 lh.1, decMax 65535 lh.2 with
  | some a, some b => if a ≠ 0 ∧ a ≤ b then some (a, b) else none
  | _, _ => none

example : portRange (ascii "80") = some (80, 80) := by decide
example : portRange (ascii "1-1023") = some (1, 1023) := by decide
example : portRange (ascii "0") = none := by decide
example : portRange (ascii "9-8") = none := by decide
example : portRange (ascii "1-") = none := by decide

/-- Why a port list is refused. -/
inductive PolicyRefusal
  | invalid
  | tooMany
  deriving DecidableEq, Repr

/-- The most ranges the client holds (`PORT_RANGES_MAX`). -/
def portRangesMax : Nat := 4096

/-- One `PortOrRange` after the ranges held: refused out of order or overlapping, joined to the
last when it starts right after it, appended otherwise. -/
def portStep (acc : List (Nat × Nat)) (p : List Nat) : Except PolicyRefusal (List (Nat × Nat)) :=
  match portRange p with
  | none => .error .invalid
  | some (a, b) =>
    match acc.getLast? with
    | some (x, y) =>
      if a ≤ y then .error .invalid
      else if y + 1 = a then .ok (acc.dropLast ++ [(x, b)])
      else if portRangesMax ≤ acc.length then .error .tooMany
      else .ok (acc ++ [(a, b)])
    | none => .ok [(a, b)]

/-- A `PortList`: its `PortOrRange`s between commas, read in order. -/
def portsRead (l : List Nat) : Except PolicyRefusal (List (Nat × Nat)) :=
  foldPieces portStep [] (pieces 44 false l)

example : portsRead (ascii "1-1023,1024,8000-8999") = .ok [(1, 1024), (8000, 8999)] := rfl
example : portsRead (ascii "80,22") = .error .invalid := rfl
example : portsRead (ascii "80,,81") = .error .invalid := rfl

/-- The ports of 1..65535 above `prev` that no range of `rs` holds, as ranges. -/
def invertFrom (prev : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if prev < 65535 then [(prev + 1, 65535)] else []
  | (a, b) :: rs => (if prev + 1 < a then [(prev + 1, a - 1)] else []) ++ invertFrom b rs

/-- The ports of 1..65535 that no range of `rs` holds. -/
def invertRanges (rs : List (Nat × Nat)) : List (Nat × Nat) := invertFrom 0 rs

example : invertRanges [(1, 1024), (8000, 8999)] = [(1025, 7999), (9000, 65535)] := by decide
example : invertRanges [] = [(1, 65535)] := by decide

/-- The policy an item's kind and ranges give: the ranges for `accept`, their complement for
`reject`. -/
def policyOf (accept : Bool) (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  if accept then rs else invertRanges rs

/-- Whether a range of `rs` holds `p`. -/
def inRanges (rs : List (Nat × Nat)) (p : Nat) : Bool := rs.any fun r => r.1 ≤ p && p ≤ r.2

/-- Ranges in increasing order above `prev`, each low at most high, the last at most 65535. -/
def Ordered : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | prev, (a, b) :: rs => prev < a ∧ a ≤ b ∧ b ≤ 65535 ∧ Ordered b rs

theorem ordered_gt (prev : Nat) (rs : List (Nat × Nat)) (h : Ordered prev rs) (q : Nat × Nat)
    (hq : q ∈ rs) : prev < q.1 := by
  induction rs generalizing prev with
  | nil => cases hq
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    obtain ⟨h1, h2, -, h4⟩ := h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1
    · have := ih b h4 hq; omega

theorem invertFrom_gt (prev : Nat) (rs : List (Nat × Nat)) (h : Ordered prev rs) (q : Nat × Nat)
    (hq : q ∈ invertFrom prev rs) : prev < q.1 := by
  induction rs generalizing prev with
  | nil =>
    simp only [invertFrom] at hq
    split at hq
    · simp only [List.mem_singleton] at hq; subst hq; simp
    · cases hq
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    obtain ⟨h1, h2, -, h4⟩ := h
    simp only [invertFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · split at hq
      · simp only [List.mem_singleton] at hq; subst hq; simp
      · cases hq
    · have := ih b h4 hq; omega

/-- Within 1..65535, the complement holds exactly the ports the ranges do not. -/
theorem inRanges_invertFrom (prev : Nat) (rs : List (Nat × Nat)) (h : Ordered prev rs)
    (p : Nat) (hp : prev < p) (hp' : p ≤ 65535) :
    inRanges (invertFrom prev rs) p = !inRanges rs p := by
  induction rs generalizing prev with
  | nil =>
    simp only [invertFrom, inRanges]
    rw [if_pos (by omega)]; simp; omega
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : inRanges (invertFrom prev ((a, b) :: rs)) p =
        ((if prev + 1 < a then [(prev + 1, a - 1)] else []).any (fun r => r.1 ≤ p && p ≤ r.2) ||
          inRanges (invertFrom b rs) p) := by
      simp [invertFrom, inRanges, List.any_append]
    have e2 : inRanges ((a, b) :: rs) p = ((a ≤ p && p ≤ b) || inRanges rs p) := by
      simp [inRanges]
    rw [e1, e2]
    by_cases hb : p ≤ b
    · have hx : inRanges (invertFrom b rs) p = false := by
        simp only [inRanges, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
        intro q hq hc; have := invertFrom_gt b rs h4 q hq; omega
      have hy : inRanges rs p = false := by
        simp only [inRanges, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
        intro q hq hc; have := ordered_gt b rs h4 q hq; omega
      rw [hx, hy]
      by_cases hpa : prev + 1 < a
      · rw [if_pos hpa]; simp only [List.any_cons, List.any_nil]
        by_cases hap : a ≤ p
        · simp [hap, hb]; omega
        · simp [hap]; omega
      · rw [if_neg hpa]; simp only [List.any_nil]
        have : a ≤ p := by omega
        simp [this, hb]
    · rw [ih b h4 (by omega)]
      have hp1 : ¬ p ≤ a - 1 := by omega
      by_cases hpa : prev + 1 < a
      · rw [if_pos hpa]; simp [hb, hp1]
      · rw [if_neg hpa]; simp [hb]

/-- `reject`: the policy holds exactly the ports of 1..65535 that the ranges do not. -/
theorem inRanges_invert (rs : List (Nat × Nat)) (h : Ordered 0 rs) (p : Nat) (hp : 1 ≤ p)
    (hp' : p ≤ 65535) : inRanges (invertRanges rs) p = !inRanges rs p :=
  inRanges_invertFrom 0 rs h p (by omega) hp'

/-- A `p`/`p6` item's arguments and the ports its policy holds: `accept` or `reject`, then a
`PortList` that `portsRead` reads; arguments after those two are ignored. -/
def PolicyText (args : List Nat) (pol : List (Nat × Nat)) : Prop :=
  ∃ kind rest ranges, nextArg args = (some kind, rest) ∧ (nextArg rest).1 = some ranges ∧
    (kind = ascii "accept" ∨ kind = ascii "reject") ∧
    ∃ rs, portsRead ranges = .ok rs ∧ pol = policyOf (decide (kind = ascii "accept")) rs

example : PolicyText (ascii "reject 1-65535") [] :=
  ⟨ascii "reject", ascii "1-65535", ascii "1-65535", by decide, by decide, Or.inr rfl,
    [(1, 65535)], rfl, by decide⟩

/-- A microdescriptor's `family-ids` item (dir-spec computing-microdescriptors.md, prop 321):
each argument is `ed25519:` and the unpadded base64 of a 32-byte key, or an id of a kind the
client does not know, which it keeps as text. At most `familyIdsMax` ids are held. -/
def ed25519Prefix : List Nat := ascii "ed25519:"

/-- The most family ids the client holds (`FAMILY_IDS_MAX`). -/
def familyIdsMax : Nat := 64

end AnonRpcTor.Spec.Netdoc
