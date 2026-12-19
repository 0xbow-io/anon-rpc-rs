import X509Verify.Proofs.Oid
import X509Verify.Proofs.Values

/-!
# Contents octets are canonical

The Rust compares identifiers and small integers as contents octets, and the specification compares
the values. DER gives each object identifier one encoding and each integer one encoding, so the two
comparisons agree.
-/

open X509.Spec.Der

namespace X509Verify

/-- The octets of the base-128 digits above the last, each with its continuation bit. -/
def encHigh (n : Nat) : Bytes :=
  if h : n = 0 then [] else encHigh (n / 128) ++ [UInt8.ofNat (128 + n % 128)]
termination_by n
decreasing_by omega

/-- A subidentifier's octets. -/
def encSub (n : Nat) : Bytes := encHigh (n / 128) ++ [UInt8.ofNat (n % 128)]

theorem encHigh_step (a : Nat) (b : UInt8) (hb : 128 ≤ b.toNat) (h : 128 * a + b.toNat % 128 ≠ 0) :
    encHigh (128 * a + b.toNat % 128) = encHigh a ++ [b] := by
  have h256 := b.toNat_lt
  rw [encHigh, dite_eq_right h, show (128 * a + b.toNat % 128) / 128 = a by omega,
    show 128 + (128 * a + b.toNat % 128) % 128 = b.toNat by omega]
  simp

theorem subs_cons_ok {acc : Option Nat} {b : UInt8} {l : Bytes} {r : List Nat}
    (h : subs acc (b :: l) = .ok r) : ¬(acc.isNone ∧ b = 0x80) ∧
      (128 ≤ b.toNat ∧ subs (some (128 * acc.getD 0 + b.toNat % 128)) l = .ok r ∨
        b.toNat < 128 ∧ ∃ vs, subs none l = .ok vs ∧
          r = (128 * acc.getD 0 + b.toNat % 128) :: vs) := by
  rw [subs_cons] at h
  by_cases h80 : acc.isNone ∧ b = 0x80
  · rw [ite_eq_left h80] at h; cases h
  rw [ite_eq_right h80] at h
  simp only at h
  by_cases hv : 128 * acc.getD 0 + b.toNat % 128 ≥ 2 ^ maxArcBits
  · simp only [ite_eq_left hv] at h; cases h
  simp only [ite_eq_right hv] at h
  refine ⟨h80, ?_⟩
  by_cases hb : b.toNat ≥ 128
  · simp only [ite_eq_left hb] at h; exact .inl ⟨hb, h⟩
  · simp only [ite_eq_right hb] at h
    cases hr : subs none l with
    | error e => rw [hr] at h; cases h
    | ok vs => rw [hr] at h; cases h; exact .inr ⟨by omega, vs, rfl, rfl⟩

theorem subs_first : ∀ (l : Bytes) (acc : Option Nat) (v : Nat) (vs : List Nat),
    subs acc l = .ok (v :: vs) → (∀ a, acc = some a → a ≠ 0) →
    ∃ d rest, l = d ++ rest ∧ encHigh (acc.getD 0) ++ d = encSub v ∧ subs none rest = .ok vs
  | [], none, v, vs, h, _ => by rw [subs_nil_none] at h; cases h
  | [], some a, v, vs, h, _ => by rw [subs_nil_some] at h; cases h
  | b :: l, acc, v, vs, h, ha => by
    have h256 := b.toNat_lt
    obtain ⟨h80, ⟨hb, h⟩ | ⟨hb, vs', hr, h⟩⟩ := subs_cons_ok h
    · have hne : 128 * acc.getD 0 + b.toNat % 128 ≠ 0 := by
        cases acc with
        | none =>
          intro h0
          apply h80
          refine ⟨rfl, ?_⟩
          have : b.toNat = 128 := by simp at h0; omega
          exact UInt8.toNat_inj.mp this
        | some a => have := ha a rfl; simp; omega
      obtain ⟨d, rest, hl, he, hs⟩ := subs_first l (some (128 * acc.getD 0 + b.toNat % 128)) v vs h
        (fun a h => by cases h; exact hne)
      refine ⟨b :: d, rest, by rw [hl]; rfl, ?_, hs⟩
      rw [← he, Option.getD_some, encHigh_step _ _ hb hne]
      simp
    · cases h
      refine ⟨[b], l, rfl, ?_, hr⟩
      rw [encSub, show (128 * acc.getD 0 + b.toNat % 128) / 128 = acc.getD 0 by omega,
        show (128 * acc.getD 0 + b.toNat % 128) % 128 = b.toNat by omega]
      simp

theorem subs_cons_ne : ∀ (l : Bytes) (acc : Option Nat) (b : UInt8), subs acc (b :: l) ≠ .ok []
  | l, acc, b, h => by
    obtain ⟨_, ⟨_, h⟩ | ⟨_, vs, _, h⟩⟩ := subs_cons_ok h
    · cases l with
      | nil => rw [subs_nil_some] at h; cases h
      | cons c l => exact subs_cons_ne l _ c h
    · cases h

theorem subs_injective : ∀ (vs : List Nat) (a b : Bytes),
    subs none a = .ok vs → subs none b = .ok vs → a = b
  | [], a, b, ha, hb => by
    have nil : ∀ l : Bytes, subs none l = .ok [] → l = [] := by
      intro l h
      cases l with
      | nil => rfl
      | cons x l => exact absurd h (subs_cons_ne l none x)
    rw [nil a ha, nil b hb]
  | v :: vs, a, b, ha, hb => by
    obtain ⟨da, ra, rfl, h1, h2⟩ := subs_first a none v vs ha (by simp)
    obtain ⟨db, rb, rfl, h3, h4⟩ := subs_first b none v vs hb (by simp)
    rw [subs_injective vs ra rb h2 h4]
    have : da = db := by
      rw [← h3] at h1
      simpa using h1
    rw [this]

/-- Contents octets that decode to the same object identifier are the same octets. -/
theorem decodeOid_injective {a b : Bytes} {l : List Nat} (ha : decodeOid a = .ok l)
    (hb : decodeOid b = .ok l) : a = b := by
  have key : ∀ c : Bytes, decodeOid c = .ok l → ∃ s rest, subs none c = .ok (s :: rest) ∧
      (if s < 40 then [0, s] else if s < 80 then [1, s - 40] else [2, s - 80]) ++ rest = l := by
    intro c h
    unfold decodeOid at h
    split at h
    · cases h
    change (subs none c >>= _) = _ at h
    cases hs : subs none c with
    | error e => rw [hs] at h; cases h
    | ok vs =>
      rw [hs] at h
      cases vs with
      | nil => cases h
      | cons s rest => exact ⟨s, rest, rfl, by simpa using h⟩
  obtain ⟨s, rs, h1, h2⟩ := key a ha
  obtain ⟨t, rt, h3, h4⟩ := key b hb
  rw [← h4] at h2
  have : s = t ∧ rs = rt := by
    split at h2 <;> rename_i c1 <;> split at h2 <;> rename_i c2 <;>
      (try split at h2) <;> (try split at h2) <;> simp at h2 <;>
      first
      | (obtain ⟨h5, h6⟩ := h2; exact ⟨by omega, h6⟩)
      | (exfalso; omega)
      | omega
  obtain ⟨rfl, rfl⟩ := this
  exact subs_injective _ _ _ h1 h3

/-- The arcs of the contents octets agree with `l` exactly when the octets are `l`'s. -/
theorem decodeOid_eq_iff {a b : Bytes} {la lb : List Nat} (ha : decodeOid a = .ok la)
    (hb : decodeOid b = .ok lb) : a = b ↔ la = lb := by
  constructor
  · rintro rfl; rw [ha] at hb; cases hb; rfl
  · rintro rfl; exact decodeOid_injective ha hb

/-- An integer from 0 to 127 is one octet. -/
theorem decodeInteger_small {c : Bytes} {v : Int} (h : decodeInteger c = .ok v) (n : Nat)
    (hn : n < 128) : v = n ↔ c = [UInt8.ofNat n] := by
  match c, h with
  | [], h => simp [decodeInteger] at h
  | [b], h =>
    have hv : v = twosComplement [b] := by simpa [decodeInteger, eq_comm] using h
    have h256 := b.toNat_lt
    simp only [List.cons.injEq, and_true]
    have hb : b = UInt8.ofNat n ↔ b.toNat = n := by
      constructor
      · rintro rfl; simp; omega
      · rintro rfl; simp
    rw [hb, hv]
    by_cases h128 : 128 ≤ b.toNat
    · have := twos_neg [b] (by simpa using h128) (by simp)
      omega
    · rw [twos_nonneg [b] (by simpa using h128)]
      simp only [octetsToNat, List.foldl_cons, List.foldl_nil]
      omega
  | b0 :: b1 :: rest, h =>
    simp only [decodeInteger] at h
    split at h
    · cases h
    rename_i hmin
    have hv : v = twosComplement (b0 :: b1 :: rest) := by simpa [eq_comm] using h
    constructor
    · intro he
      exfalso
      have hb0 := b0.toNat_lt
      have hb1 := b1.toNat_lt
      by_cases hneg : 128 ≤ b0.toNat
      · have := twos_neg (b0 :: b1 :: rest) (by simpa using hneg) (by simp)
        omega
      · rw [hv, twos_nonneg _ (by simpa using hneg), octetsToNat_cons, octetsToNat_cons]
          at he
        have hp : 1 ≤ 256 ^ rest.length := Nat.one_le_pow _ _ (by omega)
        simp only [List.length_cons, Nat.pow_succ] at he
        by_cases h0 : b0.toNat = 0
        · have hz : b0 = 0 := UInt8.toNat_inj.mp h0
          have : 128 ≤ b1.toNat := by
            by_contra hlt
            exact hmin (.inl ⟨hz, by omega⟩)
          have : 128 * 1 ≤ b1.toNat * 256 ^ rest.length := Nat.mul_le_mul this hp
          omega
        · have : 1 * (1 * 256) ≤ b0.toNat * (256 ^ rest.length * 256) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp (le_refl _))
          omega
    · intro he; cases he

end X509Verify
