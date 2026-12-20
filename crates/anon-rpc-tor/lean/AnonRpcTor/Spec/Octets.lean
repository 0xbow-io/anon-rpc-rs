/-
Octet strings as the specifications use them: a list of numbers below 256, with integers in
network order (tor-spec, "Preliminaries": "All numeric values are encoded in network
(big-endian) order").
-/
import Aeneas

namespace AnonRpcTor.Spec

/-- The number the octets spell, most significant first. -/
def be (l : List Nat) : Nat := l.foldl (fun a x => 256 * a + x) 0

/-- The `n` octets that spell `v` modulo `256 ^ n`, most significant first. -/
def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [v % 256]

/-- Every element is an octet. -/
def Octets (l : List Nat) : Prop := ∀ x ∈ l, x < 256

theorem be_nil : be [] = 0 := rfl

theorem be_append_one (l : List Nat) (x : Nat) : be (l ++ [x]) = 256 * be l + x := by
  simp [be, List.foldl_append]

theorem be_single (x : Nat) : be [x] = x := by simp [be]

theorem length_beBytes (n v : Nat) : (beBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem octets_beBytes (n v : Nat) : Octets (beBytes n v) := by
  induction n generalizing v with
  | zero => intro x hx; simp [beBytes] at hx
  | succ n ih =>
    intro x hx
    simp only [beBytes, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ih _ x hx
    · omega

theorem be_beBytes (n v : Nat) : be (beBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [beBytes, be, Nat.mod_one]
  | succ n ih =>
    rw [beBytes, be_append_one, ih, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    omega

theorem beBytes_be (l : List Nat) (h : Octets l) : beBytes l.length (be l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hx : x < 256 := h x (by simp)
    have hl : Octets l := fun y hy => h y (by simp [hy])
    rw [List.length_append, List.length_singleton, beBytes, be_append_one]
    have h1 : (256 * be l + x) / 256 = be l := by omega
    have h2 : (256 * be l + x) % 256 = x := by omega
    rw [h1, h2, ih hl]

theorem be_lt (l : List Nat) (h : Octets l) : be l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [be]
  | append_singleton l x ih =>
    have hx : x < 256 := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [be_append_one, List.length_append, List.length_singleton, Nat.pow_succ]
    nlinarith

end AnonRpcTor.Spec
