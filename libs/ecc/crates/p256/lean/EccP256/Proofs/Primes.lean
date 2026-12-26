import EccField.Pratt
import Ecc.Spec.P256

/-!
# The primes of P-256

Pratt certificates for P-256's base-field prime `p` and the order `n` of `G` (SP 800-186
§3.2.1.3), and recursively for every factor of `N − 1` above `2^24` along the way. The kernel
evaluates each Lucas check; the factors below `2^24` are `norm_num`'s.
-/

namespace EccP256.Primes

open EccField.Pratt

/-- `204061199` is prime: Lucas's test with witness 11. -/
theorem prime_204061199 : Nat.Prime 204061199 :=
  prime_of_lucas 204061199 11 [2, 11, 23, 107, 3769]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `34282281433` is prime: Lucas's test with witness 17. -/
theorem prime_34282281433 : Nat.Prime 34282281433 :=
  prime_of_lucas 34282281433 17 [2, 2, 2, 3, 7, 204061199]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_204061199)
    (by decide +kernel)

/-- `66417393611` is prime: Lucas's test with witness 6. -/
theorem prime_66417393611 : Nat.Prime 66417393611 :=
  prime_of_lucas 66417393611 6 [2, 5, 53, 173, 197, 3677]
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

/-- `11290956913871` is prime: Lucas's test with witness 13. -/
theorem prime_11290956913871 : Nat.Prime 11290956913871 :=
  prime_of_lucas 11290956913871 13 [2, 5, 17, 66417393611]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_66417393611)
    (by decide +kernel)

/-- `46076956964474543` is prime: Lucas's test with witness 5. -/
theorem prime_46076956964474543 : Nat.Prime 46076956964474543 :=
  prime_of_lucas 46076956964474543 5 [2, 23, 18169, 78283, 704251]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `774023187263532362759620327192479577272145303` is prime: Lucas's test with witness 3. -/
theorem prime_774023187263532362759620327192479577272145303 : Nat.Prime 774023187263532362759620327192479577272145303 :=
  prime_of_lucas 774023187263532362759620327192479577272145303 3 [2, 3, 3, 2411, 34282281433, 11290956913871, 46076956964474543]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_34282281433
      · exact prime_11290956913871
      · exact prime_46076956964474543)
    (by decide +kernel)

/-- `835945042244614951780389953367877943453916927241` is prime: Lucas's test with witness 11. -/
theorem prime_835945042244614951780389953367877943453916927241 : Nat.Prime 835945042244614951780389953367877943453916927241 :=
  prime_of_lucas 835945042244614951780389953367877943453916927241 11 [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]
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
      · exact prime_774023187263532362759620327192479577272145303)
    (by decide +kernel)

/-- The base field's prime is prime: Lucas's test with witness 6. -/
theorem p_prime : Nat.Prime Ecc.Spec.P256.p :=
  prime_of_lucas Ecc.Spec.P256.p 6 [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241]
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
      · norm_num
      · exact prime_835945042244614951780389953367877943453916927241)
    (by decide +kernel)

/-- `187019741` is prime: Lucas's test with witness 2. -/
theorem prime_187019741 : Nat.Prime 187019741 :=
  prime_of_lucas 187019741 2 [2, 2, 5, 9350987]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `311245691` is prime: Lucas's test with witness 2. -/
theorem prime_311245691 : Nat.Prime 311245691 :=
  prime_of_lucas 311245691 2 [2, 5, 7, 17, 29, 29, 311]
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

/-- `622491383` is prime: Lucas's test with witness 5. -/
theorem prime_622491383 : Nat.Prime 622491383 :=
  prime_of_lucas 622491383 5 [2, 311245691]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · norm_num
      · exact prime_311245691)
    (by decide +kernel)

/-- `1002328039319` is prime: Lucas's test with witness 19. -/
theorem prime_1002328039319 : Nat.Prime 1002328039319 :=
  prime_of_lucas 1002328039319 19 [2, 126241, 3969899]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `191039911` is prime: Lucas's test with witness 3. -/
theorem prime_191039911 : Nat.Prime 191039911 :=
  prime_of_lucas 191039911 3 [2, 3, 5, 41, 155317]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

/-- `208150935158385979` is prime: Lucas's test with witness 2. -/
theorem prime_208150935158385979 : Nat.Prime 208150935158385979 :=
  prime_of_lucas 208150935158385979 2 [2, 3, 11, 43, 127, 3023, 191039911]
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
      · exact prime_191039911)
    (by decide +kernel)

/-- `2624747550333869278416773953` is prime: Lucas's test with witness 7. -/
theorem prime_2624747550333869278416773953 : Nat.Prime 2624747550333869278416773953 :=
  prime_of_lucas 2624747550333869278416773953 7 [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]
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
      · exact prime_208150935158385979)
    (by decide +kernel)

/-- The order of `G` is prime: Lucas's test with witness 7. -/
theorem n_prime : Nat.Prime Ecc.Spec.P256.n :=
  prime_of_lucas Ecc.Spec.P256.n 7 [2, 2, 2, 2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741, 622491383, 1002328039319, 2624747550333869278416773953]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact prime_187019741
      · exact prime_622491383
      · exact prime_1002328039319
      · exact prime_2624747550333869278416773953)
    (by decide +kernel)


end EccP256.Primes
