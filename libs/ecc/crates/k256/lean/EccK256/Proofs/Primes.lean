import EccField.Pratt
import Ecc.Spec.Secp256k1

/-!
# The primes of secp256k1

Pratt certificates for secp256k1's base-field prime `p` and the order `n` of `G` (SEC 2 v2.0
§2.4.1), and recursively for every factor of `N − 1` above `2^24` along the way. The kernel
evaluates each Lucas check; the factors below `2^24` are `norm_num`'s.
-/

namespace EccK256.Primes

open EccField.Pratt

/-- `173378833005251801` is prime: Lucas's test with witness 6. -/
theorem prime_173378833005251801 : Nat.Prime 173378833005251801 :=
  prime_of_lucas 173378833005251801 6 [2, 2, 2, 5, 5, 2621, 24809, 13331831]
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

/-- `22149492674086928081353` is prime: Lucas's test with witness 5. -/
theorem prime_22149492674086928081353 : Nat.Prime 22149492674086928081353 :=
  prime_of_lucas 22149492674086928081353 5 [2, 2, 2, 3, 5323, 173378833005251801]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_173378833005251801)
    (by decide +kernel)

/-- `132896956044521568488119` is prime: Lucas's test with witness 6. -/
theorem prime_132896956044521568488119 : Nat.Prime 132896956044521568488119 :=
  prime_of_lucas 132896956044521568488119 6 [2, 3, 22149492674086928081353]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_22149492674086928081353)
    (by decide +kernel)

/-- `107590001` is prime: Lucas's test with witness 3. -/
theorem prime_107590001 : Nat.Prime 107590001 :=
  prime_of_lucas 107590001 3 [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · norm_num)
    (by decide +kernel)

/-- `255515944373312847190720520512484175977` is prime: Lucas's test with witness 3. -/
theorem prime_255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 :=
  prime_of_lucas 255515944373312847190720520512484175977 3 [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · norm_num
      · norm_num
      · exact prime_107590001)
    (by decide +kernel)

/-- `205115282021455665897114700593932402728804164701536103180137503955397371` is prime: Lucas's test with witness 10. -/
theorem prime_205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 :=
  prime_of_lucas 205115282021455665897114700593932402728804164701536103180137503955397371 10 [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977]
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
      · exact prime_132896956044521568488119
      · exact prime_255515944373312847190720520512484175977)
    (by decide +kernel)

/-- The base field's prime is prime: Lucas's test with witness 3. -/
theorem p_prime : Nat.Prime Ecc.Spec.Secp256k1.p :=
  prime_of_lucas Ecc.Spec.Secp256k1.p 3 [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_205115282021455665897114700593932402728804164701536103180137503955397371)
    (by decide +kernel)

/-- `107361793816595537` is prime: Lucas's test with witness 3. -/
theorem prime_107361793816595537 : Nat.Prime 107361793816595537 :=
  prime_of_lucas 107361793816595537 3 [2, 2, 2, 2, 16699, 85831, 4681609]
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

/-- `44706919` is prime: Lucas's test with witness 6. -/
theorem prime_44706919 : Nat.Prime 44706919 :=
  prime_of_lucas 44706919 6 [2, 3, 797, 9349]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `174723607534414371449` is prime: Lucas's test with witness 3. -/
theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 :=
  prime_of_lucas 174723607534414371449 3 [2, 2, 2, 17, 59, 4051, 120233, 44706919]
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
      · exact prime_44706919)
    (by decide +kernel)

/-- `545358713` is prime: Lucas's test with witness 5. -/
theorem prime_545358713 : Nat.Prime 545358713 :=
  prime_of_lucas 545358713 5 [2, 2, 2, 41, 59, 28181]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `297159362677` is prime: Lucas's test with witness 2. -/
theorem prime_297159362677 : Nat.Prime 297159362677 :=
  prime_of_lucas 297159362677 2 [2, 2, 3, 3, 11, 461, 1627771]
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

/-- `29047611873442575647497758179` is prime: Lucas's test with witness 2. -/
theorem prime_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 :=
  prime_of_lucas 29047611873442575647497758179 2 [2, 293, 305873, 545358713, 297159362677]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_545358713
      · exact prime_297159362677)
    (by decide +kernel)

/-- `341948486974166000522343609283189` is prime: Lucas's test with witness 2. -/
theorem prime_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 :=
  prime_of_lucas 341948486974166000522343609283189 2 [2, 2, 3, 3, 3, 109, 29047611873442575647497758179]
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
      · exact prime_29047611873442575647497758179)
    (by decide +kernel)

/-- The order of `G` is prime: Lucas's test with witness 7. -/
theorem n_prime : Nat.Prime Ecc.Spec.Secp256k1.n :=
  prime_of_lucas Ecc.Spec.Secp256k1.n 7 [2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189]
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
      · exact prime_107361793816595537
      · exact prime_174723607534414371449
      · exact prime_341948486974166000522343609283189)
    (by decide +kernel)

end EccK256.Primes
