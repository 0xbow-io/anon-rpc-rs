/-
The stream token bucket, written from tor-spec congestion-control.md (proposal 324 §4.1), the
rules after the cell formats: an XON of `R` bytes per second sets the bucket's refill rate and
capacity to `R` ("the bucket can hold one second of advertised traffic"), keeps its credit except
what passes the new capacity, and does not grant credit by itself; an XON of 0 sets both to the
implementation maximum; tokens are taken as data is packaged. Its Arti NOTE is the policy for
XOFF: rate and capacity 0, which drops the credit.

It states:
- `refilled`: after `e` microseconds at `r` bytes per second the credit grows by
  `min(r * e, 2^64 - 1) / 10^6` octets, never past the capacity; a gap past `refillGapMax`
  (u32::MAX / 4 seconds) is a clock jump and adds none;
- `adjusted`: a new rate and capacity keep the credit up to the new capacity;
- `granted`: a request of `w > 0` octets gets `min(w, credit)` when there is credit.
-/

namespace AnonRpcTor.Spec.FlowBucket

/-- A u64's maximum. -/
def u64Max : Nat := 2 ^ 64 - 1

/-- Microseconds a second. -/
def usPerS : Nat := 1000000

/-- The longest gap a refill counts: u32::MAX / 4 seconds, in microseconds. -/
def refillGapMax : Nat := (2 ^ 32 - 1) / 4 * usPerS

/-- The octets `e` microseconds at `r` bytes per second add, the product saturating at u64. -/
def tokensFor (r e : Nat) : Nat := min (r * e) u64Max / usPerS

/-- The credit after a refill of `e` microseconds. -/
def refilled (cap r credit e : Nat) : Nat :=
  if refillGapMax < e then credit else min cap (min (credit + tokensFor r e) u64Max)

/-- The credit after a change of capacity to `cap`. -/
def adjusted (credit cap : Nat) : Nat := min credit cap

/-- What a request of `w` octets gets from a credit of `c > 0`. -/
def granted (w c : Nat) : Nat := min w c

/-- A refill never adds more than the rate allows. -/
theorem tokensFor_le (r e : Nat) : tokensFor r e * usPerS ≤ r * e := by
  unfold tokensFor
  have := Nat.div_mul_le_self (min (r * e) u64Max) usPerS
  have := Nat.min_le_left (r * e) u64Max
  omega

/-- A refill keeps the credit within the capacity. -/
theorem refilled_le (cap r credit e : Nat) (h : credit ≤ cap) : refilled cap r credit e ≤ cap := by
  unfold refilled
  split <;> omega

/-- The credit never goes back on a refill. -/
theorem refilled_ge (cap r credit e : Nat) (h : credit ≤ cap) (hc : credit ≤ u64Max) :
    credit ≤ refilled cap r credit e := by
  unfold refilled
  split <;> omega

/-- XOFF (Arti: rate and capacity 0) drops the credit; an XON of `R` keeps it up to `R`. -/
theorem adjusted_zero (c : Nat) : adjusted c 0 = 0 := by simp [adjusted]

theorem adjusted_le (c cap : Nat) : adjusted c cap ≤ c ∧ adjusted c cap ≤ cap := by
  simp [adjusted]; omega

/-- A grant is at most the request and at most the credit, and some when both are. -/
theorem granted_le (w c : Nat) : granted w c ≤ w ∧ granted w c ≤ c := by
  simp [granted]; omega

theorem granted_pos (w c : Nat) (hw : 0 < w) (hc : 0 < c) : 0 < granted w c := by
  simp [granted]; omega

example : tokensFor 1000 1000000 = 1000 := by decide
example : tokensFor 1000 999 = 0 := by decide
example : refilled 500 1000 100 1000000 = 500 := by decide
example : refilled 5000 1000 100 1000000 = 1100 := by decide
example : adjusted 700 500 = 500 := by decide
example : granted 498 200 = 200 := by decide

end AnonRpcTor.Spec.FlowBucket
