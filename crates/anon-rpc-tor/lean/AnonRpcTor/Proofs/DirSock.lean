/-
`core::net`'s socket address parser (`stdModel.readSocket`, External/Common.lean) against the
address text of an `a` item (`Spec.Netdoc.SockText`): it reads a whole string exactly when the
string is an address the specification writes, and reads the address it writes.
-/
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Spec.DirAddr

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## Digit runs -/

theorem digitRun_eq (digit : Std.U8 → Option Nat) (l : List Std.U8) :
    digitRun digit l = ((l.takeWhile (fun b => (digit b).isSome)).filterMap digit,
      l.dropWhile (fun b => (digit b).isSome)) := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    unfold digitRun
    cases hd : digit b with
    | none => simp [hd]
    | some d => simp [hd, ih]

/-- A digit function: the digits are the octets `P` accepts, each worth `f` of it. -/
def DigitFn (digit : Std.U8 → Option Nat) (P : Nat → Bool) (f : Nat → Nat) : Prop :=
  ∀ b : Std.U8, digit b = if P b.val then some (f b.val) else none

theorem decDigit_fn : DigitFn decDigit isDigit (· - 0x30) := by
  intro b; unfold decDigit
  generalize b.val = v
  by_cases h1 : 0x30 ≤ v ∧ v ≤ 0x39
  · rw [if_pos h1, if_pos (by simp [isDigit]; omega)]
  · rw [if_neg h1, if_neg (by simp [isDigit]; omega)]

theorem hexDigit_fn : DigitFn hexDigit isHex hexVal := by
  intro b; unfold hexDigit
  generalize b.val = v
  by_cases h1 : 0x30 ≤ v ∧ v ≤ 0x39
  · rw [if_pos h1, if_pos (by simp [isHex]; omega)]
    simp only [hexVal, Option.some.injEq]; rw [if_pos (by omega)]
  rw [if_neg h1]
  by_cases h2 : 0x61 ≤ v ∧ v ≤ 0x66
  · rw [if_pos h2, if_pos (by simp [isHex]; omega)]
    simp only [hexVal, Option.some.injEq]; rw [if_neg (by omega), if_neg (by omega)]
  rw [if_neg h2]
  by_cases h3 : 0x41 ≤ v ∧ v ≤ 0x46
  · rw [if_pos h3, if_pos (by simp [isHex]; omega)]
    simp only [hexVal, Option.some.injEq]; rw [if_neg (by omega), if_pos (by omega)]
  rw [if_neg h3, if_neg (by simp [isHex]; omega)]

theorem takeWhile_fn {digit P f} (hd : DigitFn digit P f) (l : List Std.U8) :
    l.takeWhile (fun b => (digit b).isSome) = l.takeWhile (fun b => P b.val) := by
  congr 1; funext b; rw [hd b]; split <;> simp_all

theorem dropWhile_fn {digit P f} (hd : DigitFn digit P f) (l : List Std.U8) :
    l.dropWhile (fun b => (digit b).isSome) = l.dropWhile (fun b => P b.val) := by
  congr 1; funext b; rw [hd b]; split <;> simp_all

theorem filterMap_fn {digit P f} (hd : DigitFn digit P f) (t : List Std.U8)
    (ht : ∀ b ∈ t, P b.val = true) : t.filterMap digit = (nats t).map f := by
  induction t with
  | nil => rfl
  | cons b rest ih =>
    have hb := ht b (by simp)
    simp only [List.filterMap_cons, hd b, hb, ite_true, nats, List.map_cons]
    rw [ih (fun x hx => ht x (by simp [hx]))]

theorem takeWhile_all {P : Nat → Bool} (t : List Std.U8) :
    ∀ b ∈ t.takeWhile (fun b => P b.val), P b.val = true := by
  induction t with
  | nil => simp
  | cons x xs ih =>
    intro b hb
    by_cases hx : P x.val = true
    · simp only [List.takeWhile_cons, hx, ite_true, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hx
      · exact ih b hb
    · simp [List.takeWhile_cons, hx] at hb

/-- The longest run of `P` octets at the front of `p ++ r`, when `p` is one and `r` doesn't go
on with one. -/
theorem takeWhile_app {P : Nat → Bool} (p r : List Std.U8) (hp : (nats p).all P = true)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ P b.val = false) :
    (p ++ r).takeWhile (fun b => P b.val) = p ∧ (p ++ r).dropWhile (fun b => P b.val) = r := by
  induction p with
  | nil =>
    rcases hr with rfl | ⟨b, r', rfl, hb⟩
    · simp
    · simp [List.takeWhile_cons, List.dropWhile_cons, hb]
  | cons x p ih =>
    simp only [nats, List.map_cons, List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨ih1, ih2⟩ := ih hp.2
    simp [List.takeWhile_cons, List.dropWhile_cons, hp.1, ih1, ih2]

theorem digitsValue_map (radix : Nat) (f : Nat → Nat) (l : List Nat) :
    digitsValue radix (l.map f) = l.foldl (fun acc d => acc * radix + f d) 0 := by
  unfold digitsValue; rw [List.foldl_map]

theorem digitsVal_eq (l : List Nat) : digitsValue 10 (l.map (· - 0x30)) = digitsVal l := by
  rw [digitsValue_map]; rfl

theorem hexDigitsVal_eq (l : List Nat) : digitsValue 16 (l.map hexVal) = hexDigitsVal l := by
  rw [digitsValue_map]; rfl

/-- What `readNumber` reads: the longest run of digits at the front, under its conditions. -/
theorem readNumber_ok {digit P f} (hd : DigitFn digit P f) (radix : Nat) (md : Option Nat)
    (zp : Bool) (max : Nat) (l : List Std.U8) (n : Nat) (r : List Std.U8)
    (h : readNumber digit radix md zp max l = some (n, r)) :
    ∃ p, l = p ++ r ∧ p ≠ [] ∧ (nats p).all P = true ∧ n = digitsValue radix ((nats p).map f) ∧
      n ≤ max ∧ (∀ m, md = some m → p.length ≤ m) ∧
      (zp = false → p.length = 1 ∨ ((nats p).map f).head? ≠ some 0) ∧
      r = l.dropWhile (fun b => P b.val) := by
  unfold readNumber at h
  rw [digitRun_eq, takeWhile_fn hd, dropWhile_fn hd] at h
  simp only at h
  have hall := takeWhile_all (P := P) l
  rw [filterMap_fn hd _ hall] at h
  refine ⟨l.takeWhile (fun b => P b.val), ?_⟩
  split_ifs at h with h1 h2 h3 h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hne : l.takeWhile (fun b => P b.val) ≠ [] := by
    intro h0; apply h1; simp [h0]
  refine ⟨(List.takeWhile_append_dropWhile).symm, hne, ?_, rfl, by omega, ?_, ?_, rfl⟩
  · simpa [nats, List.all_eq_true] using hall
  · intro m hm; subst hm; simp at h2; simpa using h2
  · intro hzp; subst hzp
    by_cases h5 : ((List.map f (nats (List.takeWhile (fun b => P b.val) l)))).head? = some 0
    · left
      have h6 : ¬ 1 < (List.map f (nats (List.takeWhile (fun b => P b.val) l))).length := by
        intro h7; apply h4; simp only [h5, h7, decide_true, Bool.not_false, Bool.and_self]
      have hl : 0 < (List.takeWhile (fun b => P b.val) l).length := by
        rcases hq : List.takeWhile (fun b => P b.val) l with _ | ⟨x, xs⟩
        · exact absurd hq hne
        · rw [hq]; simp
      simp at h6; omega
    · right; exact h5

/-- `readNumber` reads a run of digits that meets its conditions, up to the next non-digit. -/
theorem readNumber_of {digit P f} (hd : DigitFn digit P f) (radix : Nat) (md : Option Nat)
    (zp : Bool) (max : Nat) (p r : List Std.U8) (hne : p ≠ []) (hp : (nats p).all P = true)
    (hmax : digitsValue radix ((nats p).map f) ≤ max) (hmd : ∀ m, md = some m → p.length ≤ m)
    (hz : zp = false → p.length = 1 ∨ ((nats p).map f).head? ≠ some 0)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ P b.val = false) :
    readNumber digit radix md zp max (p ++ r) = some (digitsValue radix ((nats p).map f), r) := by
  unfold readNumber
  rw [digitRun_eq, takeWhile_fn hd, dropWhile_fn hd]
  obtain ⟨h1, h2⟩ := takeWhile_app p r hp hr
  rw [h1, h2]
  have hall : ∀ b ∈ p, P b.val = true := by
    intro b hb; simp only [nats, List.all_eq_true, List.mem_map] at hp; exact hp _ ⟨b, hb, rfl⟩
  rw [filterMap_fn hd _ hall]
  simp only
  rw [if_neg (by simpa [nats] using hne)]
  rw [if_neg (by cases md with | none => simp | some m => simpa using hmd m rfl)]
  rw [if_neg (by omega)]
  rw [if_neg]
  cases zp with
  | true => simp
  | false =>
    rcases hz rfl with h | h
    · simp [nats, h]
    · cases p with
      | nil => exact absurd rfl hne
      | cons a p' =>
        intro h'
        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h'
        exact h h'.1

/-! ## Numbers -/

theorem nats_split {p : List Std.U8} {A B : List Nat} (h : nats p = A ++ B) :
    ∃ p1 p2, p = p1 ++ p2 ∧ nats p1 = A ∧ nats p2 = B := by
  obtain ⟨p1, p2, h1, h2, h3⟩ := List.map_eq_append_iff.mp h
  exact ⟨p1, p2, h1, h2, h3⟩

theorem nats_cons {p : List Std.U8} {a : Nat} {B : List Nat} (h : nats p = a :: B) :
    ∃ x p2, p = x :: p2 ∧ x.val = a ∧ nats p2 = B := by
  obtain ⟨x, p2, h1, h2, h3⟩ := List.map_eq_cons_iff.mp h
  exact ⟨x, p2, h1, h2, h3⟩

theorem decOctet_iff (p : List Nat) : DecOctet p ↔ p ≠ [] ∧ p.all isDigit = true ∧
    p.length ≤ 3 ∧ (p.length = 1 ∨ p.head? ≠ some 0x30) ∧ digitsVal p ≤ 255 := by
  unfold DecOctet
  match p with
  | [] => simp
  | [a] => simp [isDigit, digitsVal]; omega
  | [a, b] => simp [isDigit, digitsVal]; omega
  | [a, b, c] =>
    constructor
    · rintro (⟨x, h, -⟩ | ⟨x, y, h, -⟩ | ⟨x, y, h, h1, h2, h3, h4⟩ | ⟨x, y, h, h1, h2, h3, h4⟩ |
        ⟨x, h, h1, h2⟩)
      · simp at h
      · simp at h
      · simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [isDigit, digitsVal]; omega
      · simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [isDigit, digitsVal]; omega
      · simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [isDigit, digitsVal]; omega
    · rintro ⟨-, hall, -, hz, hv⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, isDigit,
        decide_eq_true_eq] at hall
      simp only [List.length_cons, List.length_nil, List.head?_cons, ne_eq, Option.some.injEq]
        at hz
      simp only [digitsVal, List.foldl_cons, List.foldl_nil] at hv
      right; right
      by_cases ha : a = 0x31
      · left; exact ⟨b, c, by rw [ha], by omega⟩
      right
      by_cases hb : b ≤ 0x34
      · left; exact ⟨b, c, by rw [show a = 0x32 by omega], by omega⟩
      · right; exact ⟨c, by rw [show a = 0x32 by omega, show b = 0x35 by omega], by omega⟩
  | a :: b :: c :: d :: rest => simp

theorem dec_head (p : List Nat) (hp : p.all isDigit = true) :
    (p.map (· - 0x30)).head? ≠ some 0 ↔ p.head? ≠ some 0x30 := by
  cases p with
  | nil => simp
  | cons a p =>
    simp only [List.all_cons, Bool.and_eq_true, isDigit, decide_eq_true_eq] at hp
    simp; omega

theorem boundary_digit {r : List Std.U8} (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false) :
    r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false := hr

/-- `read_number(10, Some(3), false)` into `u8` reads a `dec-octet`. -/
theorem readOctet_ok (l : List Std.U8) (n : Nat) (r : List Std.U8)
    (h : readNumber decDigit 10 (some 3) false 255 l = some (n, r)) :
    ∃ p, l = p ++ r ∧ DecOctet (nats p) ∧ n = digitsVal (nats p) := by
  obtain ⟨p, hl, hne, hall, hn, hmax, hmd, hz, -⟩ := readNumber_ok decDigit_fn _ _ _ _ l n r h
  rw [digitsVal_eq] at hn
  refine ⟨p, hl, (decOctet_iff _).mpr ⟨by simpa [nats] using hne, hall, by simpa using hmd 3 rfl,
    ?_, by omega⟩, hn⟩
  rcases hz rfl with h1 | h1
  · left; simpa using h1
  · right; exact (dec_head _ hall).mp h1

theorem readOctet_of (p r : List Std.U8) (hp : DecOctet (nats p))
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false) :
    readNumber decDigit 10 (some 3) false 255 (p ++ r) = some (digitsVal (nats p), r) := by
  obtain ⟨hne, hall, hlen, hz, hmax⟩ := (decOctet_iff _).mp hp
  have := readNumber_of decDigit_fn 10 (some 3) false 255 p r (by simpa [nats] using hne) hall
    (by rw [digitsVal_eq]; exact hmax) (by intro m hm; cases hm; simpa using hlen)
    (by intro _; rcases hz with h | h
        · left; simpa using h
        · right; exact (dec_head _ hall).mpr h) hr
  rw [digitsVal_eq] at this; exact this

/-- `read_number(10, None, true)` into a type whose maximum is `M` reads digits worth at most
`M`. -/
theorem readDec_ok (M : Nat) (l : List Std.U8) (n : Nat) (r : List Std.U8)
    (h : readNumber decDigit 10 none true M l = some (n, r)) :
    ∃ p, l = p ++ r ∧ DecText M (nats p) n := by
  obtain ⟨p, hl, hne, hall, hn, hmax, -, -, -⟩ := readNumber_ok decDigit_fn _ _ _ _ l n r h
  rw [digitsVal_eq] at hn
  exact ⟨p, hl, by simpa [nats] using hne, hall, hn, hmax⟩

theorem readDec_of (M : Nat) (p r : List Std.U8) (n : Nat) (hp : DecText M (nats p) n)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false) :
    readNumber decDigit 10 none true M (p ++ r) = some (n, r) := by
  obtain ⟨hne, hall, rfl, hmax⟩ := hp
  have := readNumber_of decDigit_fn 10 none true M p r (by simpa [nats] using hne) hall
    (by rw [digitsVal_eq]; exact hmax) (by intro m hm; cases hm) (by intro h; cases h) hr
  rw [digitsVal_eq] at this; exact this

theorem hexDigitsVal_lt (l : List Nat) (h : l.all isHex = true) :
    hexDigitsVal l < 16 ^ l.length := by
  unfold hexDigitsVal
  have key : ∀ (l : List Nat) (acc : Nat), l.all isHex = true →
      l.foldl (fun acc d => acc * 16 + hexVal d) acc < (acc + 1) * 16 ^ l.length := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons a l ih =>
      intro acc h
      simp only [List.all_cons, Bool.and_eq_true] at h
      have ha : hexVal a < 16 := by
        have h1 := h.1
        simp only [isHex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        unfold hexVal; split_ifs <;> omega
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      have := ih (acc * 16 + hexVal a) h.2
      calc _ < (acc * 16 + hexVal a + 1) * 16 ^ l.length := this
        _ ≤ (acc + 1) * 16 * 16 ^ l.length := by
            apply Nat.mul_le_mul_right; omega
        _ = (acc + 1) * (16 ^ l.length * 16) := by ring
  simpa using key l 0 h

/-- `read_number(16, Some(4), true)` into `u16` reads an `h16`. -/
theorem readHex_ok (l : List Std.U8) (g : Nat) (r : List Std.U8)
    (h : readNumber hexDigit 16 (some 4) true 65535 l = some (g, r)) :
    ∃ p, l = p ++ r ∧ H16 (nats p) g := by
  obtain ⟨p, hl, hne, hall, hn, -, hmd, -, -⟩ := readNumber_ok hexDigit_fn _ _ _ _ l g r h
  rw [hexDigitsVal_eq] at hn
  exact ⟨p, hl, by simpa [nats] using hne, by simpa using hmd 4 rfl, hall, hn⟩

theorem readHex_of (p r : List Std.U8) (g : Nat) (hp : H16 (nats p) g)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isHex b.val = false) :
    readNumber hexDigit 16 (some 4) true 65535 (p ++ r) = some (g, r) := by
  obtain ⟨hne, hlen, hall, rfl⟩ := hp
  have hlt := hexDigitsVal_lt _ hall
  have h4 : 16 ^ (nats p).length ≤ 65536 := by
    calc 16 ^ (nats p).length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) hlen
      _ = 65536 := by norm_num
  have := readNumber_of hexDigit_fn 16 (some 4) true 65535 p r (by simpa [nats] using hne) hall
    (by rw [hexDigitsVal_eq]; omega) (by intro m hm; cases hm; simpa using hlen)
    (by intro h; cases h) hr
  rw [hexDigitsVal_eq] at this; exact this

/-- `readNumber` reads nothing where no digit starts. -/
theorem readNumber_none {digit P f} (hd : DigitFn digit P f) (radix : Nat) (md : Option Nat)
    (zp : Bool) (max : Nat) (l : List Std.U8)
    (hl : l = [] ∨ ∃ b r', l = b :: r' ∧ P b.val = false) :
    readNumber digit radix md zp max l = none := by
  unfold readNumber
  rw [digitRun_eq, takeWhile_fn hd]
  rcases hl with rfl | ⟨b, r', rfl, hb⟩
  · simp
  · simp [List.takeWhile_cons, hb]

/-! ## IPv4 addresses -/

theorem readChar_some (c : Nat) (l r : List Std.U8) (h : readChar c l = some r) :
    ∃ b, l = b :: r ∧ b.val = c := by
  cases l with
  | nil => simp [readChar] at h
  | cons b rest =>
    simp only [readChar] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨b, rfl, by assumption⟩
    · simp at h

theorem readChar_cons (c : Nat) (b : Std.U8) (r : List Std.U8) (hb : b.val = c) :
    readChar c (b :: r) = some r := by
  simp [readChar, hb]

theorem readChar_none (c : Nat) (l : List Std.U8)
    (hl : l = [] ∨ ∃ b r', l = b :: r' ∧ b.val ≠ c) : readChar c l = none := by
  rcases hl with rfl | ⟨b, r', rfl, hb⟩
  · rfl
  · simp [readChar, hb]

/-- `read_ipv4_addr` reads an `IPv4address`. -/
theorem readIpv4_ok (l : List Std.U8) (o : Nat × Nat × Nat × Nat) (r : List Std.U8)
    (h : readIpv4 l = some (o, r)) : ∃ p, l = p ++ r ∧ Ipv4Text (nats p) o := by
  unfold readIpv4 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, l1, h1, l2, h2, b, l3, h3, l4, h4, c, l5, h5, l6, h6, d, l7, h7, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨p1, rfl, hp1, rfl⟩ := readOctet_ok _ _ _ h1
  obtain ⟨x, rfl, hx⟩ := readChar_some _ _ _ h2
  obtain ⟨p2, rfl, hp2, rfl⟩ := readOctet_ok _ _ _ h3
  obtain ⟨y, rfl, hy⟩ := readChar_some _ _ _ h4
  obtain ⟨p3, rfl, hp3, rfl⟩ := readOctet_ok _ _ _ h5
  obtain ⟨z, rfl, hz⟩ := readChar_some _ _ _ h6
  obtain ⟨p4, rfl, hp4, rfl⟩ := readOctet_ok _ _ _ h7
  refine ⟨p1 ++ x :: (p2 ++ y :: (p3 ++ z :: p4)), by simp, nats p1, nats p2, nats p3, nats p4,
    by simp [nats, hx, hy, hz], hp1, hp2, hp3, hp4, rfl⟩

theorem readIpv4_of (p r : List Std.U8) (o : Nat × Nat × Nat × Nat) (hp : Ipv4Text (nats p) o)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false) :
    readIpv4 (p ++ r) = some (o, r) := by
  obtain ⟨a, b, c, d, he, ha, hb, hc, hd, rfl⟩ := hp
  simp only [List.append_assoc, List.cons_append, List.nil_append] at he
  obtain ⟨p1, q1, rfl, rfl, hq1⟩ := nats_split he
  obtain ⟨x, q2, rfl, hx, hq2⟩ := nats_cons hq1
  obtain ⟨p2, q3, rfl, rfl, hq3⟩ := nats_split hq2
  obtain ⟨y, q4, rfl, hy, hq4⟩ := nats_cons hq3
  obtain ⟨p3, q5, rfl, rfl, hq5⟩ := nats_split hq4
  obtain ⟨z, p4, rfl, hz, rfl⟩ := nats_cons hq5
  have hdot : ∀ (w : Std.U8) (t : List Std.U8), w.val = 0x2E →
      (w :: t = [] ∨ ∃ b r', w :: t = b :: r' ∧ isDigit b.val = false) :=
    fun w t hw => Or.inr ⟨w, t, rfl, by simp [isDigit, hw]⟩
  unfold readIpv4
  simp only [List.append_assoc, List.cons_append]
  rw [readOctet_of p1 _ ha (hdot x _ hx)]
  simp only [Option.bind_eq_bind, Option.bind_some, readChar_cons _ _ _ hx]
  rw [readOctet_of p2 _ hb (hdot y _ hy)]
  simp only [Option.bind_some, readChar_cons _ _ _ hy]
  rw [readOctet_of p3 _ hc (hdot z _ hz)]
  simp only [Option.bind_some, readChar_cons _ _ _ hz]
  rw [readOctet_of p4 _ hd hr]
  rfl

/-- `read_ipv4_addr` reads nothing from hex digits that a separator or the end follows. -/
theorem readIpv4_none (p r : List Std.U8) (hp : (nats p).all isHex = true)
    (hr : r = [] ∨ ∃ b r', r = b :: r' ∧ isHex b.val = false ∧ b.val ≠ 0x2E) :
    readIpv4 (p ++ r) = none := by
  unfold readIpv4
  cases h1 : readNumber decDigit 10 (some 3) false 255 (p ++ r) with
  | none => rfl
  | some x =>
    obtain ⟨a, l1⟩ := x
    obtain ⟨-, -, -, -, -, -, -, -, hl1⟩ := readNumber_ok decDigit_fn _ _ _ _ _ _ _ h1
    have hn : readChar 0x2E l1 = none := by
      apply readChar_none
      rw [hl1, List.dropWhile_append]
      split
      · rcases hr with rfl | ⟨b, r', rfl, hb, hb46⟩
        · simp
        · have : isDigit b.val = false := by
            simp only [isHex, Bool.or_eq_false_iff] at hb; simp [isDigit, hb.1]
          right; exact ⟨b, r', by simp [List.dropWhile_cons, this], hb46⟩
      · rename_i hne
        rcases hq : p.dropWhile (fun b => isDigit b.val) with _ | ⟨w, ws⟩
        · rw [hq] at hne; simp at hne
        · right; refine ⟨w, ws ++ r, by rw [hq]; rfl, ?_⟩
          have hw : w ∈ p := (List.dropWhile_suffix _).subset (by rw [hq]; simp)
          have : isHex w.val = true := by
            simp only [nats, List.all_eq_true, List.mem_map] at hp; exact hp _ ⟨w, hw, rfl⟩
          intro h46; simp [isHex, h46] at this
    simp [hn]

/-! ## IPv6 groups -/

/-- The separator `read_groups` takes before the group at index `i`. -/
def sepOf (i : Nat) : List Nat := if 0 < i then [0x3A] else []

theorem sep_some (i : Nat) (l l0 : List Std.U8)
    (h : (if 0 < i then readChar 0x3A l else some l) = some l0) :
    ∃ s, l = s ++ l0 ∧ nats s = sepOf i := by
  unfold sepOf
  split at h
  · rename_i hi
    obtain ⟨b, rfl, hb⟩ := readChar_some _ _ _ h
    exact ⟨[b], rfl, by rw [if_pos hi]; simp [nats, hb]⟩
  · rename_i hi
    simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by rw [if_neg hi]; rfl⟩

/-- `read_groups` reads `:`-separated groups, the last an IPv4 address when it says so. -/
theorem readGroups_ok (limit : Nat) : ∀ (k i : Nat) (l : List Std.U8) (gs : List Nat) (f : Bool)
    (r : List Std.U8), i + k ≤ limit → readGroups limit k i l = (gs, f, r) →
    (gs = [] ∧ f = false ∧ r = l) ∨
    ∃ S T, l = S ++ r ∧ nats S = sepOf i ++ T ∧ GroupsText f T gs ∧ i + gs.length ≤ limit := by
  intro k
  induction k with
  | zero =>
    intro i l gs f r _ h
    simp only [readGroups, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro i l gs f r hk h
    simp only [readGroups] at h
    split at h
    · rename_i a b c d l' hv
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      split at hv
      · rename_i hlt
        obtain ⟨l0, hsep, hv4⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨s, rfl, hs⟩ := sep_some i l l0 hsep
        obtain ⟨p, rfl, hp⟩ := readIpv4_ok _ _ _ hv4
        right
        exact ⟨s ++ p, nats p, by simp, by simp [hs], .ipv4 hp, by simp; omega⟩
      · simp at hv
    · split at h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · rename_i g l' hg
        obtain ⟨l0, hsep, hhex⟩ := Option.bind_eq_some_iff.mp hg
        obtain ⟨s, rfl, hs⟩ := sep_some i l l0 hsep
        obtain ⟨p, rfl, hp⟩ := readHex_ok _ _ _ hhex
        rcases hrg : readGroups limit k (i + 1) l' with ⟨gs', f', r'⟩
        rw [hrg] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        right
        rcases ih (i + 1) l' gs' f' r' (by omega) hrg with ⟨rfl, rfl, rfl⟩ | ⟨S, T, rfl, hS, hT, hlen⟩
        · exact ⟨s ++ p, nats p, by simp, by simp [hs], .h16 hp, by simp; omega⟩
        · refine ⟨s ++ p ++ S, nats p ++ [0x3A] ++ T, by simp, ?_, .cons hp hT, by simp at hlen ⊢; omega⟩
          simp only [sepOf, show 0 < i + 1 by omega, ite_true] at hS
          simp [hs, hS]

/-- What may follow a group: the end, or an octet that is no hex digit and no `.`. -/
def Bnd (r : List Std.U8) : Prop := r = [] ∨ ∃ b r', r = b :: r' ∧ isHex b.val = false ∧ b.val ≠ 0x2E

/-- What `read_groups` stops at: no `:` that a hex digit follows. -/
def Stop (r : List Std.U8) : Prop :=
  ∀ b r', r = b :: r' → b.val = 0x3A → r' = [] ∨ ∃ c r'', r' = c :: r'' ∧ isHex c.val = false

theorem sep_eq (i : Nat) (s l : List Std.U8) (hs : nats s = sepOf i) :
    (if 0 < i then readChar 0x3A (s ++ l) else some (s ++ l)) = some l := by
  unfold sepOf at hs
  split
  · rename_i hi
    rw [if_pos hi] at hs
    obtain ⟨b, s', rfl, hb, hs'⟩ := nats_cons hs
    have : s' = [] := by simpa [nats] using hs'
    subst this
    exact readChar_cons _ _ _ hb
  · rename_i hi
    rw [if_neg hi] at hs
    have : s = [] := by simpa [nats] using hs
    subst this; rfl

theorem bnd_digit {r : List Std.U8} (h : Bnd r) :
    r = [] ∨ ∃ b r', r = b :: r' ∧ isDigit b.val = false := by
  rcases h with rfl | ⟨b, r', rfl, hb, -⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨b, r', rfl, ?_⟩
    simp only [isHex, Bool.or_eq_false_iff] at hb; simp [isDigit, hb.1]

theorem bnd_hex {r : List Std.U8} (h : Bnd r) :
    r = [] ∨ ∃ b r', r = b :: r' ∧ isHex b.val = false := by
  rcases h with rfl | ⟨b, r', rfl, hb, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, r', rfl, hb⟩

theorem bnd_colon (b : Std.U8) (r : List Std.U8) (hb : b.val = 0x3A) : Bnd (b :: r) :=
  Or.inr ⟨b, r, rfl, by simp [isHex, hb], by omega⟩

/-- `read_groups` reads no group where none starts. -/
theorem readGroups_stop (limit : Nat) (k i : Nat) (r : List Std.U8) (hi : 0 < i) (hs : Stop r) :
    readGroups limit k i r = ([], false, r) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [readGroups, hi, ite_true]
    have hnone : ∀ l', readChar 0x3A r = some l' →
        readIpv4 l' = none ∧ readNumber hexDigit 16 (some 4) true 65535 l' = none := by
      intro l' hl'
      obtain ⟨b, rfl, hb⟩ := readChar_some _ _ _ hl'
      have h1 := hs b l' rfl hb
      have h2 : l' = [] ∨ ∃ c r'', l' = c :: r'' ∧ isDigit c.val = false := by
        rcases h1 with rfl | ⟨c, r'', rfl, hc⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨c, r'', rfl, ?_⟩
          simp only [isHex, Bool.or_eq_false_iff] at hc; simp [isDigit, hc.1]
      refine ⟨?_, readNumber_none hexDigit_fn _ _ _ _ _ h1⟩
      unfold readIpv4
      rw [readNumber_none decDigit_fn _ _ _ _ _ h2]; rfl
    cases hc : readChar 0x3A r with
    | none => simp
    | some l' =>
      obtain ⟨h1, h2⟩ := hnone l' hc
      simp [h1, h2]

/-- `read_groups` reads the groups of a `GroupsText`, up to a stop. -/
theorem readGroups_of (limit : Nat) (v : Bool) (T gs : List Nat) (hT : GroupsText v T gs) :
    ∀ (k i : Nat) (S r : List Std.U8), i + k = limit → i + gs.length ≤ limit →
      nats S = sepOf i ++ T → Bnd r → Stop r →
      ∃ f, readGroups limit k i (S ++ r) = (gs, f, r) ∧ (v = false → f = false) := by
  induction hT with
  | @h16 v p g hp =>
    intro k i S r hk hlen hS hb hs
    obtain ⟨s, P, rfl, hs0, hP⟩ := nats_split hS
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hlen; omega⟩
    refine ⟨false, ?_, fun _ => rfl⟩
    have hP' : H16 (nats P) g := hP ▸ hp
    simp only [readGroups, List.append_assoc]
    rw [sep_eq i s _ hs0]
    have hv4 : readIpv4 (P ++ r) = none := readIpv4_none P r hP'.2.2.1 hb
    simp only [Option.bind_some, hv4, ite_self, readHex_of P r g hP' (bnd_hex hb)]
    rw [readGroups_stop limit k (i + 1) r (by omega) hs]
  | @ipv4 p a b c d hp =>
    intro k i S r hk hlen hS hb hs
    obtain ⟨s, P, rfl, hs0, hP⟩ := nats_split hS
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hlen; omega⟩
    refine ⟨true, ?_, fun h => by cases h⟩
    have hP' : Ipv4Text (nats P) (a, b, c, d) := hP ▸ hp
    simp only [readGroups, List.append_assoc]
    rw [sep_eq i s _ hs0]
    simp only [show i + 1 < limit by simp at hlen; omega, ite_true, Option.bind_some,
      readIpv4_of P r _ hP' (bnd_digit hb)]
  | @cons v p g s gs hp hs' ih =>
    intro k i S r hk hlen hS hb hst
    simp only [List.append_assoc] at hS
    obtain ⟨s0, Q, rfl, hs0, hQ⟩ := nats_split hS
    obtain ⟨P, S', rfl, hP, hS'⟩ := nats_split hQ
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hlen; omega⟩
    have hP' : H16 (nats P) g := hP ▸ hp
    obtain ⟨x, S'', rfl, hx, -⟩ := nats_cons hS'
    obtain ⟨f, hf, hfv⟩ := ih k (i + 1) (x :: S'') r (by omega) (by simp at hlen ⊢; omega)
      (by simp only [sepOf, show 0 < i + 1 by omega, ite_true]; simpa [nats] using hS') hb hst
    refine ⟨f, ?_, hfv⟩
    simp only [readGroups, List.append_assoc]
    rw [sep_eq i s0 _ hs0]
    have hv4 : readIpv4 (P ++ (x :: S'' ++ r)) = none :=
      readIpv4_none P _ hP'.2.2.1 (bnd_colon x _ hx)
    simp only [List.cons_append] at hv4 hf ⊢
    simp only [Option.bind_some, hv4, ite_self,
      readHex_of P _ g hP' (bnd_hex (bnd_colon x _ hx)), hf]

theorem groupsText_true {v : Bool} {T gs : List Nat} (h : GroupsText v T gs) : GroupsText true T gs := by
  induction h with
  | h16 hp => exact .h16 hp
  | ipv4 hp => exact .ipv4 hp
  | cons hp _ ih => exact .cons hp ih

/-- `read_groups` reads nothing at the first index where no group starts. -/
theorem readGroups_none0 (limit k : Nat) (r : List Std.U8) (hb : Bnd r) :
    readGroups limit k 0 r = ([], false, r) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : readIpv4 r = none := by
      unfold readIpv4; rw [readNumber_none decDigit_fn _ _ _ _ _ (bnd_digit hb)]; rfl
    have h2 := readNumber_none hexDigit_fn 16 (some 4) true 65535 r (bnd_hex hb)
    simp [readGroups, h1, h2]

/-! ## IPv6 addresses -/

/-- `read_ipv6_addr` reads an `IPv6address`. -/
theorem readIpv6_ok (l : List Std.U8) (gs : List Nat) (r : List Std.U8)
    (h : readIpv6 l = some (gs, r)) : ∃ A, l = A ++ r ∧ Ipv6Text (nats A) gs := by
  unfold readIpv6 at h
  rcases hrg : readGroups 8 8 0 l with ⟨hd, f, l1⟩
  rw [hrg] at h
  simp only at h
  have hh := readGroups_ok 8 8 0 l hd f l1 (by omega) hrg
  split at h
  · rename_i h8
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hh with ⟨rfl, -, -⟩ | ⟨S, T, rfl, hS, hT, -⟩
    · simp at h8
    · simp only [sepOf, lt_self_iff_false, ite_false, List.nil_append] at hS
      exact ⟨S, rfl, Or.inl ⟨hS ▸ groupsText_true hT, h8⟩⟩
  split at h
  · simp at h
  rename_i h8 hf
  simp only [Bool.not_eq_true] at hf
  subst hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l2, h2, l3, h3, h⟩ := h
  obtain ⟨x, rfl, hx⟩ := readChar_some _ _ _ h2
  obtain ⟨y, rfl, hy⟩ := readChar_some _ _ _ h3
  rcases hrt : readGroups (7 - hd.length) (7 - hd.length) 0 l3 with ⟨tl, f2, l4⟩
  rw [hrt] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have ht := readGroups_ok _ _ 0 l3 tl f2 l4 (by omega) hrt
  have hlen : hd.length ≤ 8 := by
    rcases hh with ⟨rfl, -, -⟩ | ⟨-, -, -, -, -, hl⟩
    · simp
    · simpa using hl
  obtain ⟨H, hHl, hH⟩ : ∃ H, l = H ++ x :: y :: l3 ∧
      (nats H = [] ∧ hd = [] ∨ GroupsText false (nats H) hd) := by
    rcases hh with ⟨rfl, -, he⟩ | ⟨S, T, hS, hST, hT, -⟩
    · exact ⟨[], he.symm, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [sepOf, lt_self_iff_false, ite_false, List.nil_append] at hST
      exact ⟨S, hS, Or.inr (hST ▸ hT)⟩
  obtain ⟨Tt, hTl, hTt, htl⟩ : ∃ Tt, l3 = Tt ++ l4 ∧
      (nats Tt = [] ∧ tl = [] ∨ GroupsText true (nats Tt) tl) ∧ tl.length ≤ 7 - hd.length := by
    rcases ht with ⟨rfl, -, rfl⟩ | ⟨S, T, hS, hST, hT, hl⟩
    · exact ⟨[], rfl, Or.inl ⟨rfl, rfl⟩, by simp⟩
    · simp only [sepOf, lt_self_iff_false, ite_false, List.nil_append] at hST
      exact ⟨S, hS, Or.inr (hST ▸ groupsText_true hT), by simpa using hl⟩
  refine ⟨H ++ x :: y :: Tt, by rw [hHl, hTl]; simp, Or.inr ⟨nats H, nats Tt, hd, tl,
    by simp [nats, hx, hy], hH, hTt, by omega, rfl⟩⟩

/-- `read_ipv6_addr` reads an `IPv6address` up to an octet that ends it. -/
theorem readIpv6_of (A r : List Std.U8) (gs : List Nat) (hA : Ipv6Text (nats A) gs)
    (hb : Bnd r) (hc : r = [] ∨ ∃ b r', r = b :: r' ∧ b.val ≠ 0x3A) :
    readIpv6 (A ++ r) = some (gs, r) := by
  have hst : Stop r := by
    intro b r' he hb'
    rcases hc with rfl | ⟨b2, r2, rfl, hb2⟩
    · cases he
    · simp only [List.cons.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact absurd hb' hb2
  unfold readIpv6
  rcases hA with ⟨hT, h8⟩ | ⟨h, t, hs, ts, he, hH, hTt, hlen, rfl⟩
  · obtain ⟨f, hf, -⟩ := readGroups_of 8 true _ gs hT 8 0 A r (by omega) (by omega)
      (by simp [sepOf]) hb hst
    rw [hf]
    simp [h8]
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    obtain ⟨H, Q, rfl, hHn, hQ⟩ := nats_split he
    obtain ⟨x, Q1, rfl, hx, hQ1⟩ := nats_cons hQ
    obtain ⟨y, Tt, rfl, hy, hTn⟩ := nats_cons hQ1
    have hhead : readGroups 8 8 0 (H ++ x :: y :: Tt ++ r) = (hs, false, x :: y :: Tt ++ r) := by
      rcases hH with ⟨rfl, rfl⟩ | hH
      · have : H = [] := by simpa [nats] using hHn
        subst this
        exact readGroups_none0 8 8 _ (bnd_colon x _ hx)
      · obtain ⟨f, hf, hfv⟩ := readGroups_of 8 false h hs hH 8 0 H (x :: y :: Tt ++ r) (by omega)
          (by omega) (by simp [sepOf, hHn]) (bnd_colon x _ hx)
          (by
            intro b r' he' hb'
            simp only [List.cons_append, List.cons.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            exact Or.inr ⟨y, Tt ++ r, rfl, by simp [isHex, hy]⟩)
        rw [hfv rfl] at hf
        simpa using hf
    have htail : readGroups (7 - hs.length) (7 - hs.length) 0 (Tt ++ r) = (ts, false, r) ∨
        ∃ f, readGroups (7 - hs.length) (7 - hs.length) 0 (Tt ++ r) = (ts, f, r) := by
      rcases hTt with ⟨rfl, rfl⟩ | hTt
      · have : Tt = [] := by simpa [nats] using hTn
        subst this
        exact Or.inl (readGroups_none0 _ _ r hb)
      · obtain ⟨f, hf, -⟩ := readGroups_of (7 - hs.length) true t ts hTt (7 - hs.length) 0 Tt r (by omega)
          (by omega) (by simp [sepOf, hTn]) hb hst
        exact Or.inr ⟨f, hf⟩
    simp only [List.append_assoc, List.cons_append] at hhead ⊢
    rw [hhead]
    simp only [show ¬ hs.length = 8 by omega, ite_false, Bool.false_eq_true, Option.bind_eq_bind,
      readChar_cons _ _ _ hx, readChar_cons _ _ _ hy, Option.bind_some]
    rcases htail with hf | ⟨f, hf⟩ <;> rw [hf]

/-! ## Socket addresses -/

/-- The `SocketAddr` the client keeps for an address the specification writes. -/
def sockOf : SockVal → core.net.socket_addr.SocketAddr
  | .v4 o port => .V4 (socketV4Of (o, port))
  | .v6 gs zone port => .V6 ⟨ipv6Of gs, ⟨BitVec.ofNat 16 port⟩, 0#u32, ⟨BitVec.ofNat 32 zone⟩⟩

theorem readPort_ok (l r : List Std.U8) (n : Nat) (h : readPort l = some (n, r)) :
    ∃ c P, l = c :: P ++ r ∧ c.val = 0x3A ∧ DecText 65535 (nats P) n := by
  unfold readPort at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l1, h1, h2⟩ := h
  obtain ⟨c, rfl, hc⟩ := readChar_some _ _ _ h1
  obtain ⟨P, rfl, hP⟩ := readDec_ok _ _ _ _ h2
  exact ⟨c, P, rfl, hc, hP⟩

theorem readPort_of (c : Std.U8) (P : List Std.U8) (n : Nat) (hc : c.val = 0x3A)
    (hP : DecText 65535 (nats P) n) : readPort (c :: P) = some (n, []) := by
  unfold readPort
  simp only [Option.bind_eq_bind, readChar_cons _ _ _ hc, Option.bind_some]
  simpa using readDec_of 65535 P [] n hP (Or.inl rfl)

theorem bnd_of (b : Std.U8) (r : List Std.U8) (h1 : isHex b.val = false) (h2 : b.val ≠ 0x2E) :
    Bnd (b :: r) := Or.inr ⟨b, r, rfl, h1, h2⟩

/-- `SocketAddr::from_str`'s parser reads a whole string exactly when it is an address that
`SockText` writes, and reads that address. -/
theorem readSocket_iff (w : List Std.U8) (x : core.net.socket_addr.SocketAddr) :
    readSocket w = some (x, []) ↔ ∃ s, SockText (nats w) s ∧ x = sockOf s := by
  constructor
  · intro h
    unfold readSocket at h
    split at h
    · rename_i p l' hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold readSocketV4 at hv
      simp only [Option.bind_eq_bind] at hv
      obtain ⟨⟨ip, l1⟩, h1, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨⟨port, l2⟩, h2, he⟩ := Option.bind_eq_some_iff.mp hv
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨A, rfl, hA⟩ := readIpv4_ok _ _ _ h1
      obtain ⟨c, P, rfl, hc, hP⟩ := readPort_ok _ _ _ h2
      exact ⟨.v4 ip port, by simpa [nats, hc] using SockText.v4 hA hP, rfl⟩
    · rename_i hv4
      obtain ⟨⟨⟨g, scope, port⟩, l'⟩, hv, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold readSocketV6 at hv
      simp only [Option.bind_eq_bind] at hv
      obtain ⟨l1, h1, hv1⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨⟨ip, l2⟩, h2, hv2⟩ := Option.bind_eq_some_iff.mp hv1
      simp only at hv2
      clear hv hv1
      obtain ⟨b, rfl, hb⟩ := readChar_some _ _ _ h1
      obtain ⟨A, rfl, hA⟩ := readIpv6_ok _ _ _ h2
      cases hz : (readChar 0x25 l2).bind (readNumber decDigit 10 none true 4294967295) with
      | none =>
        rw [hz] at hv2
        obtain ⟨l3, h3, hv3⟩ := Option.bind_eq_some_iff.mp hv2
        obtain ⟨⟨port', l4⟩, h4, he⟩ := Option.bind_eq_some_iff.mp hv3
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
        obtain ⟨d, rfl, hd⟩ := readChar_some _ _ _ h3
        obtain ⟨c, P, rfl, hc, hP⟩ := readPort_ok _ _ _ h4
        exact ⟨.v6 ip 0 port', by simpa [nats, hb, hc, hd] using SockText.v6 hA hP, rfl⟩
      | some zr =>
        obtain ⟨zone, l3⟩ := zr
        rw [hz] at hv2
        obtain ⟨l4, h4, hv3⟩ := Option.bind_eq_some_iff.mp hv2
        obtain ⟨⟨port', l5⟩, h5, he⟩ := Option.bind_eq_some_iff.mp hv3
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
        obtain ⟨l6, h6, h7⟩ := Option.bind_eq_some_iff.mp hz
        obtain ⟨e, rfl, he⟩ := readChar_some _ _ _ h6
        obtain ⟨Z, rfl, hZ⟩ := readDec_ok _ _ _ _ h7
        obtain ⟨d, rfl, hd⟩ := readChar_some _ _ _ h4
        obtain ⟨c, P, rfl, hc, hP⟩ := readPort_ok _ _ _ h5
        exact ⟨.v6 ip zone port', by simpa [nats, hb, hc, hd, he] using SockText.v6Zone hA hZ hP,
          rfl⟩
  · rintro ⟨s, hs, rfl⟩
    generalize hn : nats w = L at hs
    cases hs with
    | @v4 a p o port ha hp =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hn
      obtain ⟨A, Q, rfl, rfl, hQ⟩ := nats_split hn
      obtain ⟨c, P, rfl, hc, rfl⟩ := nats_cons hQ
      have h4 : readSocketV4 (A ++ c :: P) = some ((o, port), []) := by
        unfold readSocketV4
        rw [readIpv4_of A (c :: P) o ha (Or.inr ⟨c, P, rfl, by simp [isDigit, hc]⟩)]
        simp only [Option.bind_eq_bind, Option.bind_some, readPort_of c P port hc hp]
      unfold readSocket; rw [h4]; rfl
    | @v6 a p gs port ha hp =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hn
      obtain ⟨b, Q, rfl, hb, hQ⟩ := nats_cons hn
      obtain ⟨A, Q1, rfl, rfl, hQ1⟩ := nats_split hQ
      obtain ⟨d, Q2, rfl, hd, hQ2⟩ := nats_cons hQ1
      obtain ⟨c, P, rfl, hc, rfl⟩ := nats_cons hQ2
      have h4 : readSocketV4 (b :: (A ++ d :: c :: P)) = none := by
        unfold readSocketV4 readIpv4
        rw [readNumber_none decDigit_fn _ _ _ _ _ (Or.inr ⟨b, _, rfl, by simp [isDigit, hb]⟩)]
        rfl
      have h6 : readSocketV6 (b :: (A ++ d :: c :: P)) = some ((gs, 0, port), []) := by
        unfold readSocketV6
        rw [readChar_cons _ _ _ hb]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [readIpv6_of A (d :: c :: P) gs ha (bnd_of d _ (by simp [isHex, hd]) (by omega))
          (Or.inr ⟨d, _, rfl, by omega⟩)]
        simp only [Option.bind_some, readChar_none 0x25 (d :: c :: P) (Or.inr ⟨d, _, rfl, by omega⟩),
          Option.bind_none, readChar_cons _ _ _ hd, readPort_of c P port hc hp]
      unfold readSocket; rw [h4]; simp only [h6]; rfl
    | @v6Zone a z p gs zone port ha hz hp =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hn
      obtain ⟨b, Q, rfl, hb, hQ⟩ := nats_cons hn
      obtain ⟨A, Q1, rfl, rfl, hQ1⟩ := nats_split hQ
      obtain ⟨e, Q2, rfl, he, hQ2⟩ := nats_cons hQ1
      obtain ⟨Z, Q3, rfl, rfl, hQ3⟩ := nats_split hQ2
      obtain ⟨d, Q4, rfl, hd, hQ4⟩ := nats_cons hQ3
      obtain ⟨c, P, rfl, hc, rfl⟩ := nats_cons hQ4
      have h4 : readSocketV4 (b :: (A ++ e :: (Z ++ d :: c :: P))) = none := by
        unfold readSocketV4 readIpv4
        rw [readNumber_none decDigit_fn _ _ _ _ _ (Or.inr ⟨b, _, rfl, by simp [isDigit, hb]⟩)]
        rfl
      have h6 : readSocketV6 (b :: (A ++ e :: (Z ++ d :: c :: P))) =
          some ((gs, zone, port), []) := by
        unfold readSocketV6
        rw [readChar_cons _ _ _ hb]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [readIpv6_of A _ gs ha (bnd_of e _ (by simp [isHex, he]) (by omega))
          (Or.inr ⟨e, _, rfl, by omega⟩)]
        simp only [Option.bind_some, readChar_cons _ _ _ he,
          readDec_of _ Z (d :: c :: P) zone hz (Or.inr ⟨d, _, rfl, by simp [isDigit, hd]⟩),
          readChar_cons _ _ _ hd, readPort_of c P port hc hp]
      unfold readSocket; rw [h4]; simp only [h6]; rfl

end AnonRpcTor.Proofs.Dir
