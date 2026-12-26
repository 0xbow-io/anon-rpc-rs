import EccField.Pratt
import Ecc25519.Proofs.Basic

/-!
# The primes of Edwards25519

Pratt certificates for the base-field prime `p = 2^255 − 19` (RFC 7748 §4.1, RFC 8032 §5.1) and
the order `L` of the base point (RFC 8032 §5.1, SP 800-186 §3.2.3.1), and recursively for every
factor of `N − 1` above `2^24` along the way. The kernel evaluates each Lucas check; the factors
below `2^24` are `norm_num`'s.
-/

namespace Ecc25519.Primes

open EccField.Pratt

/-- `31757755568855353` is prime: Lucas's test with witness 10. -/
theorem prime_31757755568855353 : Nat.Prime 31757755568855353 :=
  prime_of_lucas 31757755568855353 10 [2, 2, 2, 3, 31, 107, 223, 4153, 430751]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `1919519569386763` is prime: Lucas's test with witness 2. -/
theorem prime_1919519569386763 : Nat.Prime 1919519569386763 :=
  prime_of_lucas 1919519569386763 2 [2, 3, 7, 19, 47, 47, 127, 8574133]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `2773320623` is prime: Lucas's test with witness 5. -/
theorem prime_2773320623 : Nat.Prime 2773320623 :=
  prime_of_lucas 2773320623 5 [2, 2437, 569003]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `72106336199` is prime: Lucas's test with witness 7. -/
theorem prime_72106336199 : Nat.Prime 72106336199 :=
  prime_of_lucas 72106336199 7 [2, 13, 2773320623]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_2773320623)
    (by decide +kernel)

/-- `75445702479781427272750846543864801` is prime: Lucas's test with witness 7. -/
theorem prime_75445702479781427272750846543864801 : Nat.Prime 75445702479781427272750846543864801 :=
  prime_of_lucas 75445702479781427272750846543864801 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_72106336199
      · exact prime_1919519569386763)
    (by decide +kernel)

/-- `74058212732561358302231226437062788676166966415465897661863160754340907` is prime: Lucas's test with witness 2. -/
theorem prime_74058212732561358302231226437062788676166966415465897661863160754340907 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 :=
  prime_of_lucas 74058212732561358302231226437062788676166966415465897661863160754340907 2 [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_31757755568855353
      · exact prime_75445702479781427272750846543864801)
    (by decide +kernel)

/-- RFC 7748 §4.1's `p = 2^255 − 19` is prime: Lucas's test with witness 2. -/
theorem p_prime : Nat.Prime Ecc25519.p :=
  prime_of_lucas Ecc25519.p 2 [2, 2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_74058212732561358302231226437062788676166966415465897661863160754340907)
    (by decide +kernel)

/-- `58964693` is prime: Lucas's test with witness 2. -/
theorem prime_58964693 : Nat.Prime 58964693 :=
  prime_of_lucas 58964693 2 [2, 2, 14741173]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `3044861653679985063343` is prime: Lucas's test with witness 5. -/
theorem prime_3044861653679985063343 : Nat.Prime 3044861653679985063343 :=
  prime_of_lucas 3044861653679985063343 5 [2, 3, 11, 30703, 82163, 132667, 137849]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `198211423230930754013084525763697` is prime: Lucas's test with witness 5. -/
theorem prime_198211423230930754013084525763697 : Nat.Prime 198211423230930754013084525763697 :=
  prime_of_lucas 198211423230930754013084525763697 5 [2, 2, 2, 2, 3, 23, 58964693, 3044861653679985063343]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_58964693
      · exact prime_3044861653679985063343)
    (by decide +kernel)

/-- `292386187` is prime: Lucas's test with witness 2. -/
theorem prime_292386187 : Nat.Prime 292386187 :=
  prime_of_lucas 292386187 2 [2, 3, 3, 3, 3, 307, 5879]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `213441916511` is prime: Lucas's test with witness 13. -/
theorem prime_213441916511 : Nat.Prime 213441916511 :=
  prime_of_lucas 213441916511 13 [2, 5, 73, 292386187]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_292386187)
    (by decide +kernel)

/-- `1257559732178653` is prime: Lucas's test with witness 2. -/
theorem prime_1257559732178653 : Nat.Prime 1257559732178653 :=
  prime_of_lucas 1257559732178653 2 [2, 2, 3, 7, 23, 531581, 1224481]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `4434155615661930479` is prime: Lucas's test with witness 17. -/
theorem prime_4434155615661930479 : Nat.Prime 4434155615661930479 :=
  prime_of_lucas 4434155615661930479 17 [2, 41, 43, 1257559732178653]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_1257559732178653)
    (by decide +kernel)

/-- `172054593956031949258510691` is prime: Lucas's test with witness 2. -/
theorem prime_172054593956031949258510691 : Nat.Prime 172054593956031949258510691 :=
  prime_of_lucas 172054593956031949258510691 2 [2, 5, 1361, 2851, 4434155615661930479]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_4434155615661930479)
    (by decide +kernel)

/-- `19757330305831588566944191468367130476339` is prime: Lucas's test with witness 2. -/
theorem prime_19757330305831588566944191468367130476339 : Nat.Prime 19757330305831588566944191468367130476339 :=
  prime_of_lucas 19757330305831588566944191468367130476339 2 [2, 269, 213441916511, 172054593956031949258510691]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_213441916511
      · exact prime_172054593956031949258510691)
    (by decide +kernel)

/-- `276602624281642239937218680557139826668747` is prime: Lucas's test with witness 2. -/
theorem prime_276602624281642239937218680557139826668747 : Nat.Prime 276602624281642239937218680557139826668747 :=
  prime_of_lucas 276602624281642239937218680557139826668747 2 [2, 7, 19757330305831588566944191468367130476339]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_19757330305831588566944191468367130476339)
    (by decide +kernel)

/-- RFC 8032 §5.1's `L`, SP 800-186 §3.2.3.1's `n`, is prime: Lucas's test with witness 2. -/
theorem L_prime : Nat.Prime Ecc.Spec.Ed25519.L :=
  prime_of_lucas Ecc.Spec.Ed25519.L 2 [2, 2, 3, 11, 198211423230930754013084525763697, 276602624281642239937218680557139826668747]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_198211423230930754013084525763697
      · exact prime_276602624281642239937218680557139826668747)
    (by decide +kernel)

end Ecc25519.Primes
