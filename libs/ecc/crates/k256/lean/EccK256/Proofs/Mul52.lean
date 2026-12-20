/-
`FieldElement::mul` and `square` of `src/base_field.rs`, libsecp256k1's 5x52 product with its
interleaved folds, against `F_p`. For inputs with limbs 0 to 3 below `2^56` and limb 4 below
`2^52`, the columns of the product accumulate in 128 bits without overflow, and the result's
value is the product modulo `p = 2^256 − K`, with `K = 0x1000003D1`.
-/
import EccK256.Proofs.Field52

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

namespace ecc_k256
open Arith

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 600 in
/-- **`mul` is the product modulo `p`**, within the bound every operation keeps. -/
theorem mul_limbs (a b : base_field.FieldElement) (hla : Loose a.n) (hlb : Loose b.n) :
    base_field.FieldElement.mul a b ⦃ r =>
      Tight r.n ∧ Cong (val52 r.n) (val52 a.n * val52 b.n) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, ha⟩ := arr5_cases a.n
  obtain ⟨b0, b1, b2, b3, b4, hb⟩ := arr5_cases b.n
  rw [ha] at hla ⊢
  rw [hb] at hlb ⊢
  obtain ⟨ba0, ba1, ba2, ba3, ba4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hla
  obtain ⟨bb0, bb1, bb2, bb3, bb4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hlb
  unfold base_field.FieldElement.mul
  rw [ha, hb]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with wide_spec ba0 bb3 as ⟨i, hi, bi'⟩
  have bi : i.val < 2^112 := lt_of_lt_of_le bi' (by norm_num)
  clear bi'
  step with wide_spec ba1 bb2 as ⟨i1, hi1, bi1'⟩
  have bi1 : i1.val < 2^112 := lt_of_lt_of_le bi1' (by norm_num)
  clear bi1'
  step with add128 bi bi1 (by norm_num) as ⟨i2, hi2, bi2'⟩
  have bi2 : i2.val < 2^113 := lt_of_lt_of_le bi2' (by norm_num)
  clear bi2'
  step with wide_spec ba2 bb1 as ⟨i3, hi3, bi3'⟩
  have bi3 : i3.val < 2^112 := lt_of_lt_of_le bi3' (by norm_num)
  clear bi3'
  step with add128 bi2 bi3 (by norm_num) as ⟨i4, hi4, bi4'⟩
  have bi4 : i4.val < 2^114 := lt_of_lt_of_le bi4' (by norm_num)
  clear bi4'
  step with wide_spec ba3 bb0 as ⟨i5, hi5, bi5'⟩
  have bi5 : i5.val < 2^112 := lt_of_lt_of_le bi5' (by norm_num)
  clear bi5'
  step with add128 bi4 bi5 (by norm_num) as ⟨d, hd, bd'⟩
  have bd : d.val < 2^115 := lt_of_lt_of_le bd' (by norm_num)
  clear bd'
  step with wide_spec ba4 bb4 as ⟨c, hc, bc'⟩
  have bc : c.val < 2^104 := lt_of_lt_of_le bc' (by norm_num)
  clear bc'
  step with cast64 c as ⟨i6, hi6, bi6'⟩
  have bi6 : i6.val < 2^64 := lt_of_lt_of_le bi6' (by norm_num)
  clear bi6'
  step with r_spec as ⟨i7, hi7, bi7⟩
  step with wide_spec bi7 bi6 as ⟨i8, hi8, bi8'⟩
  have bi8 : i8.val < 2^101 := lt_of_lt_of_le bi8' (by norm_num)
  clear bi8'
  rw [hi7] at hi8
  step with add128 bd bi8 (by norm_num) as ⟨d1, hd1, bd1'⟩
  have bd1 : d1.val < 2^116 := lt_of_lt_of_le bd1' (by norm_num)
  clear bd1'
  step with shr128 (k := 64) (s := 64#i32) (by rfl) (by norm_num) bc as ⟨c1, hc1, bc1'⟩
  have bc1 : c1.val < 2^41 := lt_of_lt_of_le bc1' (by norm_num)
  clear bc1'
  step with low_spec d1 as ⟨t3, ht3, bt3'⟩
  have bt3 : t3.val < 2^52 := lt_of_lt_of_le bt3' (by norm_num)
  clear bt3'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd1 as ⟨d2, hd2, bd2'⟩
  have bd2 : d2.val < 2^65 := lt_of_lt_of_le bd2' (by norm_num)
  clear bd2'
  step with wide_spec ba0 bb4 as ⟨i9, hi9, bi9'⟩
  have bi9 : i9.val < 2^108 := lt_of_lt_of_le bi9' (by norm_num)
  clear bi9'
  step with wide_spec ba1 bb3 as ⟨i10, hi10, bi10'⟩
  have bi10 : i10.val < 2^112 := lt_of_lt_of_le bi10' (by norm_num)
  clear bi10'
  step with add128 bi9 bi10 (by norm_num) as ⟨i11, hi11, bi11'⟩
  have bi11 : i11.val < 2^113 := lt_of_lt_of_le bi11' (by norm_num)
  clear bi11'
  step with wide_spec ba2 bb2 as ⟨i12, hi12, bi12'⟩
  have bi12 : i12.val < 2^112 := lt_of_lt_of_le bi12' (by norm_num)
  clear bi12'
  step with add128 bi11 bi12 (by norm_num) as ⟨i13, hi13, bi13'⟩
  have bi13 : i13.val < 2^114 := lt_of_lt_of_le bi13' (by norm_num)
  clear bi13'
  step with wide_spec ba3 bb1 as ⟨i14, hi14, bi14'⟩
  have bi14 : i14.val < 2^112 := lt_of_lt_of_le bi14' (by norm_num)
  clear bi14'
  step with add128 bi13 bi14 (by norm_num) as ⟨i15, hi15, bi15'⟩
  have bi15 : i15.val < 2^115 := lt_of_lt_of_le bi15' (by norm_num)
  clear bi15'
  step with wide_spec ba4 bb0 as ⟨i16, hi16, bi16'⟩
  have bi16 : i16.val < 2^108 := lt_of_lt_of_le bi16' (by norm_num)
  clear bi16'
  step with add128 bi15 bi16 (by norm_num) as ⟨i17, hi17, bi17'⟩
  have bi17 : i17.val < 2^116 := lt_of_lt_of_le bi17' (by norm_num)
  clear bi17'
  step with add128 bd2 bi17 (by norm_num) as ⟨d3, hd3, bd3'⟩
  have bd3 : d3.val < 2^117 := lt_of_lt_of_le bd3' (by norm_num)
  clear bd3'
  step with shl64_exact (k := 12) (s := 12#i32) (by rfl) (by norm_num) bi7 (by norm_num) as ⟨i18, hi18, bi18'⟩
  have bi18 : i18.val < 2^49 := lt_of_lt_of_le bi18' (by norm_num)
  clear bi18'
  rw [hi7] at hi18
  step with cast64_exact bc1 (by norm_num) as ⟨i19, hi19, bi19'⟩
  have bi19 : i19.val < 2^41 := lt_of_lt_of_le bi19' (by norm_num)
  clear bi19'
  step with wide_spec bi18 bi19 as ⟨i20, hi20, bi20'⟩
  have bi20 : i20.val < 2^90 := lt_of_lt_of_le bi20' (by norm_num)
  clear bi20'
  rw [hi18] at hi20
  step with add128 bd3 bi20 (by norm_num) as ⟨d4, hd4, bd4'⟩
  have bd4 : d4.val < 2^118 := lt_of_lt_of_le bd4' (by norm_num)
  clear bd4'
  step with low_spec d4 as ⟨t4, ht4, bt4'⟩
  have bt4 : t4.val < 2^52 := lt_of_lt_of_le bt4' (by norm_num)
  clear bt4'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd4 as ⟨d5, hd5, bd5'⟩
  have bd5 : d5.val < 2^67 := lt_of_lt_of_le bd5' (by norm_num)
  clear bd5'
  step with shr64 (k := 48) (s := 48#i32) (by rfl) (by norm_num) bt4 as ⟨tx, htx, btx'⟩
  have btx : tx.val < 2^5 := lt_of_lt_of_le btx' (by norm_num)
  clear btx'
  replace btx : tx.val < 2^4 := by omega
  step with and48 t4 as ⟨t41, ht41, bt41'⟩
  have bt41 : t41.val < 2^48 := lt_of_lt_of_le bt41' (by norm_num)
  clear bt41'
  step with wide_spec ba0 bb0 as ⟨c2, hc2, bc2'⟩
  have bc2 : c2.val < 2^112 := lt_of_lt_of_le bc2' (by norm_num)
  clear bc2'
  step with wide_spec ba1 bb4 as ⟨i21, hi21, bi21'⟩
  have bi21 : i21.val < 2^108 := lt_of_lt_of_le bi21' (by norm_num)
  clear bi21'
  step with wide_spec ba2 bb3 as ⟨i22, hi22, bi22'⟩
  have bi22 : i22.val < 2^112 := lt_of_lt_of_le bi22' (by norm_num)
  clear bi22'
  step with add128 bi21 bi22 (by norm_num) as ⟨i23, hi23, bi23'⟩
  have bi23 : i23.val < 2^113 := lt_of_lt_of_le bi23' (by norm_num)
  clear bi23'
  step with wide_spec ba3 bb2 as ⟨i24, hi24, bi24'⟩
  have bi24 : i24.val < 2^112 := lt_of_lt_of_le bi24' (by norm_num)
  clear bi24'
  step with add128 bi23 bi24 (by norm_num) as ⟨i25, hi25, bi25'⟩
  have bi25 : i25.val < 2^114 := lt_of_lt_of_le bi25' (by norm_num)
  clear bi25'
  step with wide_spec ba4 bb1 as ⟨i26, hi26, bi26'⟩
  have bi26 : i26.val < 2^108 := lt_of_lt_of_le bi26' (by norm_num)
  clear bi26'
  step with add128 bi25 bi26 (by norm_num) as ⟨i27, hi27, bi27'⟩
  have bi27 : i27.val < 2^115 := lt_of_lt_of_le bi27' (by norm_num)
  clear bi27'
  step with add128 bd5 bi27 (by norm_num) as ⟨d6, hd6, bd6'⟩
  have bd6 : d6.val < 2^116 := lt_of_lt_of_le bd6' (by norm_num)
  clear bd6'
  step with low_spec d6 as ⟨i28, hi28, bi28'⟩
  have bi28 : i28.val < 2^52 := lt_of_lt_of_le bi28' (by norm_num)
  clear bi28'
  step with shl64_exact (k := 4) (s := 4#i32) (by rfl) (by norm_num) bi28 (by norm_num) as ⟨i29, hi29, bi29'⟩
  have bi29 : i29.val < 2^56 := lt_of_lt_of_le bi29' (by norm_num)
  clear bi29'
  step with or_spec hi29 btx bi29 as ⟨u0, hu0, bu0'⟩
  have bu0 : u0.val < 2^57 := lt_of_lt_of_le bu0' (by norm_num)
  clear bu0'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd6 as ⟨d7, hd7, bd7'⟩
  have bd7 : d7.val < 2^65 := lt_of_lt_of_le bd7' (by norm_num)
  clear bd7'
  step with wide_spec bu0 (show base_field.C.val < 2^33 by rw [c_val]; norm_num) as ⟨i30, hi30, bi30'⟩
  have bi30 : i30.val < 2^90 := lt_of_lt_of_le bi30' (by norm_num)
  clear bi30'
  rw [c_val] at hi30
  step with add128 bc2 bi30 (by norm_num) as ⟨c3, hc3, bc3'⟩
  have bc3 : c3.val < 2^113 := lt_of_lt_of_le bc3' (by norm_num)
  clear bc3'
  step with low_spec c3 as ⟨r0, hr0, br0'⟩
  have br0 : r0.val < 2^52 := lt_of_lt_of_le br0' (by norm_num)
  clear br0'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc3 as ⟨c4, hc4, bc4'⟩
  have bc4 : c4.val < 2^62 := lt_of_lt_of_le bc4' (by norm_num)
  clear bc4'
  step with wide_spec ba0 bb1 as ⟨i31, hi31, bi31'⟩
  have bi31 : i31.val < 2^112 := lt_of_lt_of_le bi31' (by norm_num)
  clear bi31'
  step with wide_spec ba1 bb0 as ⟨i32, hi32, bi32'⟩
  have bi32 : i32.val < 2^112 := lt_of_lt_of_le bi32' (by norm_num)
  clear bi32'
  step with add128 bi31 bi32 (by norm_num) as ⟨i33, hi33, bi33'⟩
  have bi33 : i33.val < 2^113 := lt_of_lt_of_le bi33' (by norm_num)
  clear bi33'
  step with add128 bc4 bi33 (by norm_num) as ⟨c5, hc5, bc5'⟩
  have bc5 : c5.val < 2^114 := lt_of_lt_of_le bc5' (by norm_num)
  clear bc5'
  step with wide_spec ba2 bb4 as ⟨i34, hi34, bi34'⟩
  have bi34 : i34.val < 2^108 := lt_of_lt_of_le bi34' (by norm_num)
  clear bi34'
  step with wide_spec ba3 bb3 as ⟨i35, hi35, bi35'⟩
  have bi35 : i35.val < 2^112 := lt_of_lt_of_le bi35' (by norm_num)
  clear bi35'
  step with add128 bi34 bi35 (by norm_num) as ⟨i36, hi36, bi36'⟩
  have bi36 : i36.val < 2^113 := lt_of_lt_of_le bi36' (by norm_num)
  clear bi36'
  step with wide_spec ba4 bb2 as ⟨i37, hi37, bi37'⟩
  have bi37 : i37.val < 2^108 := lt_of_lt_of_le bi37' (by norm_num)
  clear bi37'
  step with add128 bi36 bi37 (by norm_num) as ⟨i38, hi38, bi38'⟩
  have bi38 : i38.val < 2^114 := lt_of_lt_of_le bi38' (by norm_num)
  clear bi38'
  step with add128 bd7 bi38 (by norm_num) as ⟨d8, hd8, bd8'⟩
  have bd8 : d8.val < 2^115 := lt_of_lt_of_le bd8' (by norm_num)
  clear bd8'
  step with low_spec d8 as ⟨i39, hi39, bi39'⟩
  have bi39 : i39.val < 2^52 := lt_of_lt_of_le bi39' (by norm_num)
  clear bi39'
  step with wide_spec bi39 bi7 as ⟨i40, hi40, bi40'⟩
  have bi40 : i40.val < 2^89 := lt_of_lt_of_le bi40' (by norm_num)
  clear bi40'
  rw [hi7] at hi40
  step with add128 bc5 bi40 (by norm_num) as ⟨c6, hc6, bc6'⟩
  have bc6 : c6.val < 2^115 := lt_of_lt_of_le bc6' (by norm_num)
  clear bc6'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd8 as ⟨d9, hd9, bd9'⟩
  have bd9 : d9.val < 2^64 := lt_of_lt_of_le bd9' (by norm_num)
  clear bd9'
  step with low_spec c6 as ⟨r1, hr1, br1'⟩
  have br1 : r1.val < 2^52 := lt_of_lt_of_le br1' (by norm_num)
  clear br1'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc6 as ⟨c7, hc7, bc7'⟩
  have bc7 : c7.val < 2^64 := lt_of_lt_of_le bc7' (by norm_num)
  clear bc7'
  step with wide_spec ba0 bb2 as ⟨i41, hi41, bi41'⟩
  have bi41 : i41.val < 2^112 := lt_of_lt_of_le bi41' (by norm_num)
  clear bi41'
  step with wide_spec ba1 bb1 as ⟨i42, hi42, bi42'⟩
  have bi42 : i42.val < 2^112 := lt_of_lt_of_le bi42' (by norm_num)
  clear bi42'
  step with add128 bi41 bi42 (by norm_num) as ⟨i43, hi43, bi43'⟩
  have bi43 : i43.val < 2^113 := lt_of_lt_of_le bi43' (by norm_num)
  clear bi43'
  step with wide_spec ba2 bb0 as ⟨i44, hi44, bi44'⟩
  have bi44 : i44.val < 2^112 := lt_of_lt_of_le bi44' (by norm_num)
  clear bi44'
  step with add128 bi43 bi44 (by norm_num) as ⟨i45, hi45, bi45'⟩
  have bi45 : i45.val < 2^114 := lt_of_lt_of_le bi45' (by norm_num)
  clear bi45'
  step with add128 bc7 bi45 (by norm_num) as ⟨c8, hc8, bc8'⟩
  have bc8 : c8.val < 2^115 := lt_of_lt_of_le bc8' (by norm_num)
  clear bc8'
  step with wide_spec ba3 bb4 as ⟨i46, hi46, bi46'⟩
  have bi46 : i46.val < 2^108 := lt_of_lt_of_le bi46' (by norm_num)
  clear bi46'
  step with wide_spec ba4 bb3 as ⟨i47, hi47, bi47'⟩
  have bi47 : i47.val < 2^108 := lt_of_lt_of_le bi47' (by norm_num)
  clear bi47'
  step with add128 bi46 bi47 (by norm_num) as ⟨i48, hi48, bi48'⟩
  have bi48 : i48.val < 2^109 := lt_of_lt_of_le bi48' (by norm_num)
  clear bi48'
  step with add128 bd9 bi48 (by norm_num) as ⟨d10, hd10, bd10'⟩
  have bd10 : d10.val < 2^110 := lt_of_lt_of_le bd10' (by norm_num)
  clear bd10'
  step with cast64 d10 as ⟨i49, hi49, bi49'⟩
  have bi49 : i49.val < 2^64 := lt_of_lt_of_le bi49' (by norm_num)
  clear bi49'
  step with wide_spec bi7 bi49 as ⟨i50, hi50, bi50'⟩
  have bi50 : i50.val < 2^101 := lt_of_lt_of_le bi50' (by norm_num)
  clear bi50'
  rw [hi7] at hi50
  step with add128 bc8 bi50 (by norm_num) as ⟨c9, hc9, bc9'⟩
  have bc9 : c9.val < 2^116 := lt_of_lt_of_le bc9' (by norm_num)
  clear bc9'
  step with shr128 (k := 64) (s := 64#i32) (by rfl) (by norm_num) bd10 as ⟨d11, hd11, bd11'⟩
  have bd11 : d11.val < 2^47 := lt_of_lt_of_le bd11' (by norm_num)
  clear bd11'
  step with low_spec c9 as ⟨r2, hr2, br2'⟩
  have br2 : r2.val < 2^52 := lt_of_lt_of_le br2' (by norm_num)
  clear br2'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc9 as ⟨c10, hc10, bc10'⟩
  have bc10 : c10.val < 2^65 := lt_of_lt_of_le bc10' (by norm_num)
  clear bc10'
  step with shl64_exact (k := 12) (s := 12#i32) (by rfl) (by norm_num) bi7 (by norm_num) as ⟨i51, hi51, bi51'⟩
  have bi51 : i51.val < 2^49 := lt_of_lt_of_le bi51' (by norm_num)
  clear bi51'
  rw [hi7] at hi51
  step with cast64_exact bd11 (by norm_num) as ⟨i52, hi52, bi52'⟩
  have bi52 : i52.val < 2^47 := lt_of_lt_of_le bi52' (by norm_num)
  clear bi52'
  step with wide_spec bi51 bi52 as ⟨i53, hi53, bi53'⟩
  have bi53 : i53.val < 2^96 := lt_of_lt_of_le bi53' (by norm_num)
  clear bi53'
  rw [hi51] at hi53
  step with cast128 bt3 as ⟨i54, hi54, bi54'⟩
  have bi54 : i54.val < 2^52 := lt_of_lt_of_le bi54' (by norm_num)
  clear bi54'
  step with add128 bi53 bi54 (by norm_num) as ⟨i55, hi55, bi55'⟩
  have bi55 : i55.val < 2^97 := lt_of_lt_of_le bi55' (by norm_num)
  clear bi55'
  step with add128 bc10 bi55 (by norm_num) as ⟨c11, hc11, bc11'⟩
  have bc11 : c11.val < 2^98 := lt_of_lt_of_le bc11' (by norm_num)
  clear bc11'
  step with low_spec c11 as ⟨r3, hr3, br3'⟩
  have br3 : r3.val < 2^52 := lt_of_lt_of_le br3' (by norm_num)
  clear br3'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc11 as ⟨c12, hc12, bc12'⟩
  have bc12 : c12.val < 2^47 := lt_of_lt_of_le bc12' (by norm_num)
  clear bc12'
  step with cast128 bt41 as ⟨i56, hi56, bi56'⟩
  have bi56 : i56.val < 2^48 := lt_of_lt_of_le bi56' (by norm_num)
  clear bi56'
  step with add128 bc12 bi56 (by norm_num) as ⟨c13, hc13, bc13'⟩
  have bc13 : c13.val < 2^49 := lt_of_lt_of_le bc13' (by norm_num)
  clear bc13'
  step with cast64_exact bc13 (by norm_num) as ⟨i57, hi57, bi57'⟩
  have bi57 : i57.val < 2^49 := lt_of_lt_of_le bi57' (by norm_num)
  clear bi57'
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨br0, br1, br2, br3, bi57⟩, ?_⟩
  unfold Cong
  rw [val52_make5]
  apply cast_fold _ _
    (2^160 * i6.val + 2^224 * i19.val + u0.val + 2^56 * i39.val + 2^108 * i49.val + 2^172 * i52.val)
  rw [val52_make5, val52_make5]
  have ec : c.val = i6.val + 2^64 * c1.val := by
    rw [hi6, hc1]; exact (Nat.mod_add_div _ _).symm
  have ed1 : d1.val = t3.val + 2^52 * d2.val := by
    rw [ht3, hd2]; exact (Nat.mod_add_div _ _).symm
  have ed4 : d4.val = t4.val + 2^52 * d5.val := by
    rw [ht4, hd5]; exact (Nat.mod_add_div _ _).symm
  have et4 : t4.val = t41.val + 2^48 * tx.val := by
    rw [ht41, htx]; exact (Nat.mod_add_div _ _).symm
  have ed6 : d6.val = i28.val + 2^52 * d7.val := by
    rw [hi28, hd7]; exact (Nat.mod_add_div _ _).symm
  have ec3 : c3.val = r0.val + 2^52 * c4.val := by
    rw [hr0, hc4]; exact (Nat.mod_add_div _ _).symm
  have ed8 : d8.val = i39.val + 2^52 * d9.val := by
    rw [hi39, hd9]; exact (Nat.mod_add_div _ _).symm
  have ec6 : c6.val = r1.val + 2^52 * c7.val := by
    rw [hr1, hc7]; exact (Nat.mod_add_div _ _).symm
  have ed10 : d10.val = i49.val + 2^64 * d11.val := by
    rw [hi49, hd11]; exact (Nat.mod_add_div _ _).symm
  have ec9 : c9.val = r2.val + 2^52 * c10.val := by
    rw [hr2, hc10]; exact (Nat.mod_add_div _ _).symm
  have ec11 : c11.val = r3.val + 2^52 * c12.val := by
    rw [hr3, hc12]; exact (Nat.mod_add_div _ _).symm
  have zhi := congrArg (Nat.cast : ℕ → ℤ) hi
  have zhi1 := congrArg (Nat.cast : ℕ → ℤ) hi1
  have zhi2 := congrArg (Nat.cast : ℕ → ℤ) hi2
  have zhi3 := congrArg (Nat.cast : ℕ → ℤ) hi3
  have zhi4 := congrArg (Nat.cast : ℕ → ℤ) hi4
  have zhi5 := congrArg (Nat.cast : ℕ → ℤ) hi5
  have zhd := congrArg (Nat.cast : ℕ → ℤ) hd
  have zhc := congrArg (Nat.cast : ℕ → ℤ) hc
  have zhi8 := congrArg (Nat.cast : ℕ → ℤ) hi8
  have zhd1 := congrArg (Nat.cast : ℕ → ℤ) hd1
  have zhi9 := congrArg (Nat.cast : ℕ → ℤ) hi9
  have zhi10 := congrArg (Nat.cast : ℕ → ℤ) hi10
  have zhi11 := congrArg (Nat.cast : ℕ → ℤ) hi11
  have zhi12 := congrArg (Nat.cast : ℕ → ℤ) hi12
  have zhi13 := congrArg (Nat.cast : ℕ → ℤ) hi13
  have zhi14 := congrArg (Nat.cast : ℕ → ℤ) hi14
  have zhi15 := congrArg (Nat.cast : ℕ → ℤ) hi15
  have zhi16 := congrArg (Nat.cast : ℕ → ℤ) hi16
  have zhi17 := congrArg (Nat.cast : ℕ → ℤ) hi17
  have zhd3 := congrArg (Nat.cast : ℕ → ℤ) hd3
  have zhi19 := congrArg (Nat.cast : ℕ → ℤ) hi19
  have zhi20 := congrArg (Nat.cast : ℕ → ℤ) hi20
  have zhd4 := congrArg (Nat.cast : ℕ → ℤ) hd4
  have zhc2 := congrArg (Nat.cast : ℕ → ℤ) hc2
  have zhi21 := congrArg (Nat.cast : ℕ → ℤ) hi21
  have zhi22 := congrArg (Nat.cast : ℕ → ℤ) hi22
  have zhi23 := congrArg (Nat.cast : ℕ → ℤ) hi23
  have zhi24 := congrArg (Nat.cast : ℕ → ℤ) hi24
  have zhi25 := congrArg (Nat.cast : ℕ → ℤ) hi25
  have zhi26 := congrArg (Nat.cast : ℕ → ℤ) hi26
  have zhi27 := congrArg (Nat.cast : ℕ → ℤ) hi27
  have zhd6 := congrArg (Nat.cast : ℕ → ℤ) hd6
  have zhi29 := congrArg (Nat.cast : ℕ → ℤ) hi29
  have zhu0 := congrArg (Nat.cast : ℕ → ℤ) hu0
  have zhi30 := congrArg (Nat.cast : ℕ → ℤ) hi30
  have zhc3 := congrArg (Nat.cast : ℕ → ℤ) hc3
  have zhi31 := congrArg (Nat.cast : ℕ → ℤ) hi31
  have zhi32 := congrArg (Nat.cast : ℕ → ℤ) hi32
  have zhi33 := congrArg (Nat.cast : ℕ → ℤ) hi33
  have zhc5 := congrArg (Nat.cast : ℕ → ℤ) hc5
  have zhi34 := congrArg (Nat.cast : ℕ → ℤ) hi34
  have zhi35 := congrArg (Nat.cast : ℕ → ℤ) hi35
  have zhi36 := congrArg (Nat.cast : ℕ → ℤ) hi36
  have zhi37 := congrArg (Nat.cast : ℕ → ℤ) hi37
  have zhi38 := congrArg (Nat.cast : ℕ → ℤ) hi38
  have zhd8 := congrArg (Nat.cast : ℕ → ℤ) hd8
  have zhi40 := congrArg (Nat.cast : ℕ → ℤ) hi40
  have zhc6 := congrArg (Nat.cast : ℕ → ℤ) hc6
  have zhi41 := congrArg (Nat.cast : ℕ → ℤ) hi41
  have zhi42 := congrArg (Nat.cast : ℕ → ℤ) hi42
  have zhi43 := congrArg (Nat.cast : ℕ → ℤ) hi43
  have zhi44 := congrArg (Nat.cast : ℕ → ℤ) hi44
  have zhi45 := congrArg (Nat.cast : ℕ → ℤ) hi45
  have zhc8 := congrArg (Nat.cast : ℕ → ℤ) hc8
  have zhi46 := congrArg (Nat.cast : ℕ → ℤ) hi46
  have zhi47 := congrArg (Nat.cast : ℕ → ℤ) hi47
  have zhi48 := congrArg (Nat.cast : ℕ → ℤ) hi48
  have zhd10 := congrArg (Nat.cast : ℕ → ℤ) hd10
  have zhi50 := congrArg (Nat.cast : ℕ → ℤ) hi50
  have zhc9 := congrArg (Nat.cast : ℕ → ℤ) hc9
  have zhi52 := congrArg (Nat.cast : ℕ → ℤ) hi52
  have zhi53 := congrArg (Nat.cast : ℕ → ℤ) hi53
  have zhi54 := congrArg (Nat.cast : ℕ → ℤ) hi54
  have zhi55 := congrArg (Nat.cast : ℕ → ℤ) hi55
  have zhc11 := congrArg (Nat.cast : ℕ → ℤ) hc11
  have zhi56 := congrArg (Nat.cast : ℕ → ℤ) hi56
  have zhc13 := congrArg (Nat.cast : ℕ → ℤ) hc13
  have zhi57 := congrArg (Nat.cast : ℕ → ℤ) hi57
  have zec := congrArg (Nat.cast : ℕ → ℤ) ec
  have zed1 := congrArg (Nat.cast : ℕ → ℤ) ed1
  have zed4 := congrArg (Nat.cast : ℕ → ℤ) ed4
  have zet4 := congrArg (Nat.cast : ℕ → ℤ) et4
  have zed6 := congrArg (Nat.cast : ℕ → ℤ) ed6
  have zec3 := congrArg (Nat.cast : ℕ → ℤ) ec3
  have zed8 := congrArg (Nat.cast : ℕ → ℤ) ed8
  have zec6 := congrArg (Nat.cast : ℕ → ℤ) ec6
  have zed10 := congrArg (Nat.cast : ℕ → ℤ) ed10
  have zec9 := congrArg (Nat.cast : ℕ → ℤ) ec9
  have zec11 := congrArg (Nat.cast : ℕ → ℤ) ec11
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi zhi1 zhi2 zhi3 zhi4
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi5 zhd zhc zhi8 zhd1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi9 zhi10 zhi11 zhi12 zhi13
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi14 zhi15 zhi16 zhi17 zhd3
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi19 zhi20 zhd4 zhc2 zhi21
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi22 zhi23 zhi24 zhi25 zhi26
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi27 zhd6 zhi29 zhu0 zhi30
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhc3 zhi31 zhi32 zhi33 zhc5
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi34 zhi35 zhi36 zhi37 zhi38
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhd8 zhi40 zhc6 zhi41 zhi42
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi43 zhi44 zhi45 zhc8 zhi46
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi47 zhi48 zhd10 zhi50 zhc9
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi52 zhi53 zhi54 zhi55 zhc11
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi56 zhc13 zhi57 zec zed1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zed4 zet4 zed6 zec3 zed8
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zec6 zed10 zec9 zec11
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (2^156) * zhi + (2^156) * zhi1 + (2^156) * zhi2 + (2^156) * zhi3 + (2^156) *
    zhi4 + (2^156) * zhi5 + (2^156) * zhd + (2^416) * zhc + (2^156) * zhi8 + (2^156) * zhd1 +
    (2^208) * zhi9 + (2^208) * zhi10 + (2^208) * zhi11 + (2^208) * zhi12 + (2^208) * zhi13 +
    (2^208) * zhi14 + (2^208) * zhi15 + (2^208) * zhi16 + (2^208) * zhi17 + (2^208) * zhd3 +
    (2^480) * zhi19 + (2^208) * zhi20 + (2^208) * zhd4 + (1) * zhc2 + (2^260) * zhi21 + (2^260) *
    zhi22 + (2^260) * zhi23 + (2^260) * zhi24 + (2^260) * zhi25 + (2^260) * zhi26 + (2^260) *
    zhi27 + (2^260) * zhd6 + (2^256) * zhi29 + (2^256) * zhu0 + (1) * zhi30 + (1) * zhc3 + (2^52)
    * zhi31 + (2^52) * zhi32 + (2^52) * zhi33 + (2^52) * zhc5 + (2^312) * zhi34 + (2^312) * zhi35
    + (2^312) * zhi36 + (2^312) * zhi37 + (2^312) * zhi38 + (2^312) * zhd8 + (2^52) * zhi40 +
    (2^52) * zhc6 + (2^104) * zhi41 + (2^104) * zhi42 + (2^104) * zhi43 + (2^104) * zhi44 +
    (2^104) * zhi45 + (2^104) * zhc8 + (2^364) * zhi46 + (2^364) * zhi47 + (2^364) * zhi48 +
    (2^364) * zhd10 + (2^104) * zhi50 + (2^104) * zhc9 + (2^428) * zhi52 + (2^156) * zhi53 +
    (2^156) * zhi54 + (2^156) * zhi55 + (2^156) * zhc11 + (2^208) * zhi56 + (2^208) * zhc13 +
    (2^208) * zhi57 + (-2^416) * zec + (-2^156) * zed1 + (-2^208) * zed4 + (-2^208) * zet4 +
    (-2^260) * zed6 + (-1) * zec3 + (-2^312) * zed8 + (-2^52) * zec6 + (-2^364) * zed10 +
    (-2^104) * zec9 + (-2^156) * zec11

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 600 in
/-- **`square` is the square modulo `p`**, within the same bound. -/
theorem square_limbs (a : base_field.FieldElement) (hla : Loose a.n) :
    base_field.FieldElement.square a ⦃ r =>
      Tight r.n ∧ Cong (val52 r.n) (val52 a.n * val52 a.n) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, ha⟩ := arr5_cases a.n
  rw [ha] at hla ⊢
  obtain ⟨ba0, ba1, ba2, ba3, ba4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hla
  unfold base_field.FieldElement.square
  rw [ha]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with mul64 ba0 (show (2#u64).val < 3 by decide) (by norm_num) as ⟨i, hi, bi'⟩
  have bi : i.val < 2^58 := lt_of_lt_of_le bi' (by norm_num)
  clear bi'
  have bi2 : i.val < 2^57 := by rw [hi]; change _ * 2 < _; omega
  clear bi; rename' bi2 => bi
  change i.val = a0.val * 2 at hi
  step with wide_spec bi ba3 as ⟨i1, hi1, bi1'⟩
  have bi1 : i1.val < 2^113 := lt_of_lt_of_le bi1' (by norm_num)
  clear bi1'
  rw [hi, show a0.val * 2 * a3.val = 2 * (a0.val * a3.val) by ring] at hi1
  step with mul64 ba1 (show (2#u64).val < 3 by decide) (by norm_num) as ⟨i2, hi2, bi2'⟩
  have bi2 : i2.val < 2^58 := lt_of_lt_of_le bi2' (by norm_num)
  clear bi2'
  have bi22 : i2.val < 2^57 := by rw [hi2]; change _ * 2 < _; omega
  clear bi2; rename' bi22 => bi2
  change i2.val = a1.val * 2 at hi2
  step with wide_spec bi2 ba2 as ⟨i3, hi3, bi3'⟩
  have bi3 : i3.val < 2^113 := lt_of_lt_of_le bi3' (by norm_num)
  clear bi3'
  rw [hi2, show a1.val * 2 * a2.val = 2 * (a1.val * a2.val) by ring] at hi3
  step with add128 bi1 bi3 (by norm_num) as ⟨d, hd, bd'⟩
  have bd : d.val < 2^114 := lt_of_lt_of_le bd' (by norm_num)
  clear bd'
  step with wide_spec ba4 ba4 as ⟨c, hc, bc'⟩
  have bc : c.val < 2^104 := lt_of_lt_of_le bc' (by norm_num)
  clear bc'
  step with cast64 c as ⟨i4, hi4, bi4'⟩
  have bi4 : i4.val < 2^64 := lt_of_lt_of_le bi4' (by norm_num)
  clear bi4'
  step with r_spec as ⟨i5, hi5, bi5⟩
  step with wide_spec bi5 bi4 as ⟨i6, hi6, bi6'⟩
  have bi6 : i6.val < 2^101 := lt_of_lt_of_le bi6' (by norm_num)
  clear bi6'
  rw [hi5] at hi6
  step with add128 bd bi6 (by norm_num) as ⟨d1, hd1, bd1'⟩
  have bd1 : d1.val < 2^115 := lt_of_lt_of_le bd1' (by norm_num)
  clear bd1'
  step with shr128 (k := 64) (s := 64#i32) (by rfl) (by norm_num) bc as ⟨c1, hc1, bc1'⟩
  have bc1 : c1.val < 2^41 := lt_of_lt_of_le bc1' (by norm_num)
  clear bc1'
  step with low_spec d1 as ⟨t3, ht3, bt3'⟩
  have bt3 : t3.val < 2^52 := lt_of_lt_of_le bt3' (by norm_num)
  clear bt3'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd1 as ⟨d2, hd2, bd2'⟩
  have bd2 : d2.val < 2^64 := lt_of_lt_of_le bd2' (by norm_num)
  clear bd2'
  step with mul64 ba4 (show (2#u64).val < 3 by decide) (by norm_num) as ⟨a41, ha41, ba41'⟩
  have ba41 : a41.val < 2^54 := lt_of_lt_of_le ba41' (by norm_num)
  clear ba41'
  have ba412 : a41.val < 2^53 := by rw [ha41]; change _ * 2 < _; omega
  clear ba41; rename' ba412 => ba41
  change a41.val = a4.val * 2 at ha41
  step with wide_spec ba0 ba41 as ⟨i7, hi7, bi7'⟩
  have bi7 : i7.val < 2^109 := lt_of_lt_of_le bi7' (by norm_num)
  clear bi7'
  rw [ha41, show a0.val * (a4.val * 2) = 2 * (a0.val * a4.val) by ring] at hi7
  step with wide_spec bi2 ba3 as ⟨i8, hi8, bi8'⟩
  have bi8 : i8.val < 2^113 := lt_of_lt_of_le bi8' (by norm_num)
  clear bi8'
  rw [hi2, show a1.val * 2 * a3.val = 2 * (a1.val * a3.val) by ring] at hi8
  step with add128 bi7 bi8 (by norm_num) as ⟨i9, hi9, bi9'⟩
  have bi9 : i9.val < 2^114 := lt_of_lt_of_le bi9' (by norm_num)
  clear bi9'
  step with wide_spec ba2 ba2 as ⟨i10, hi10, bi10'⟩
  have bi10 : i10.val < 2^112 := lt_of_lt_of_le bi10' (by norm_num)
  clear bi10'
  step with add128 bi9 bi10 (by norm_num) as ⟨i11, hi11, bi11'⟩
  have bi11 : i11.val < 2^115 := lt_of_lt_of_le bi11' (by norm_num)
  clear bi11'
  step with add128 bd2 bi11 (by norm_num) as ⟨d3, hd3, bd3'⟩
  have bd3 : d3.val < 2^116 := lt_of_lt_of_le bd3' (by norm_num)
  clear bd3'
  step with shl64_exact (k := 12) (s := 12#i32) (by rfl) (by norm_num) bi5 (by norm_num) as ⟨i12, hi12, bi12'⟩
  have bi12 : i12.val < 2^49 := lt_of_lt_of_le bi12' (by norm_num)
  clear bi12'
  rw [hi5] at hi12
  step with cast64_exact bc1 (by norm_num) as ⟨i13, hi13, bi13'⟩
  have bi13 : i13.val < 2^41 := lt_of_lt_of_le bi13' (by norm_num)
  clear bi13'
  step with wide_spec bi12 bi13 as ⟨i14, hi14, bi14'⟩
  have bi14 : i14.val < 2^90 := lt_of_lt_of_le bi14' (by norm_num)
  clear bi14'
  rw [hi12] at hi14
  step with add128 bd3 bi14 (by norm_num) as ⟨d4, hd4, bd4'⟩
  have bd4 : d4.val < 2^117 := lt_of_lt_of_le bd4' (by norm_num)
  clear bd4'
  step with low_spec d4 as ⟨t4, ht4, bt4'⟩
  have bt4 : t4.val < 2^52 := lt_of_lt_of_le bt4' (by norm_num)
  clear bt4'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd4 as ⟨d5, hd5, bd5'⟩
  have bd5 : d5.val < 2^66 := lt_of_lt_of_le bd5' (by norm_num)
  clear bd5'
  step with shr64 (k := 48) (s := 48#i32) (by rfl) (by norm_num) bt4 as ⟨tx, htx, btx'⟩
  have btx : tx.val < 2^5 := lt_of_lt_of_le btx' (by norm_num)
  clear btx'
  replace btx : tx.val < 2^4 := by omega
  step with and48 t4 as ⟨t41, ht41, bt41'⟩
  have bt41 : t41.val < 2^48 := lt_of_lt_of_le bt41' (by norm_num)
  clear bt41'
  step with wide_spec ba0 ba0 as ⟨c2, hc2, bc2'⟩
  have bc2 : c2.val < 2^112 := lt_of_lt_of_le bc2' (by norm_num)
  clear bc2'
  step with wide_spec ba1 ba41 as ⟨i15, hi15, bi15'⟩
  have bi15 : i15.val < 2^109 := lt_of_lt_of_le bi15' (by norm_num)
  clear bi15'
  rw [ha41, show a1.val * (a4.val * 2) = 2 * (a1.val * a4.val) by ring] at hi15
  step with mul64 ba2 (show (2#u64).val < 3 by decide) (by norm_num) as ⟨i16, hi16, bi16'⟩
  have bi16 : i16.val < 2^58 := lt_of_lt_of_le bi16' (by norm_num)
  clear bi16'
  have bi162 : i16.val < 2^57 := by rw [hi16]; change _ * 2 < _; omega
  clear bi16; rename' bi162 => bi16
  change i16.val = a2.val * 2 at hi16
  step with wide_spec bi16 ba3 as ⟨i17, hi17, bi17'⟩
  have bi17 : i17.val < 2^113 := lt_of_lt_of_le bi17' (by norm_num)
  clear bi17'
  rw [hi16, show a2.val * 2 * a3.val = 2 * (a2.val * a3.val) by ring] at hi17
  step with add128 bi15 bi17 (by norm_num) as ⟨i18, hi18, bi18'⟩
  have bi18 : i18.val < 2^114 := lt_of_lt_of_le bi18' (by norm_num)
  clear bi18'
  step with add128 bd5 bi18 (by norm_num) as ⟨d6, hd6, bd6'⟩
  have bd6 : d6.val < 2^115 := lt_of_lt_of_le bd6' (by norm_num)
  clear bd6'
  step with low_spec d6 as ⟨i19, hi19, bi19'⟩
  have bi19 : i19.val < 2^52 := lt_of_lt_of_le bi19' (by norm_num)
  clear bi19'
  step with shl64_exact (k := 4) (s := 4#i32) (by rfl) (by norm_num) bi19 (by norm_num) as ⟨i20, hi20, bi20'⟩
  have bi20 : i20.val < 2^56 := lt_of_lt_of_le bi20' (by norm_num)
  clear bi20'
  step with or_spec hi20 btx bi20 as ⟨u0, hu0, bu0'⟩
  have bu0 : u0.val < 2^57 := lt_of_lt_of_le bu0' (by norm_num)
  clear bu0'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd6 as ⟨d7, hd7, bd7'⟩
  have bd7 : d7.val < 2^64 := lt_of_lt_of_le bd7' (by norm_num)
  clear bd7'
  step with wide_spec bu0 (show base_field.C.val < 2^33 by rw [c_val]; norm_num) as ⟨i21, hi21, bi21'⟩
  have bi21 : i21.val < 2^90 := lt_of_lt_of_le bi21' (by norm_num)
  clear bi21'
  rw [c_val] at hi21
  step with add128 bc2 bi21 (by norm_num) as ⟨c3, hc3, bc3'⟩
  have bc3 : c3.val < 2^113 := lt_of_lt_of_le bc3' (by norm_num)
  clear bc3'
  step with low_spec c3 as ⟨r0, hr0, br0'⟩
  have br0 : r0.val < 2^52 := lt_of_lt_of_le br0' (by norm_num)
  clear br0'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc3 as ⟨c4, hc4, bc4'⟩
  have bc4 : c4.val < 2^62 := lt_of_lt_of_le bc4' (by norm_num)
  clear bc4'
  step with wide_spec bi ba1 as ⟨i22, hi22, bi22'⟩
  have bi22 : i22.val < 2^113 := lt_of_lt_of_le bi22' (by norm_num)
  clear bi22'
  rw [hi, show a0.val * 2 * a1.val = 2 * (a0.val * a1.val) by ring] at hi22
  step with add128 bc4 bi22 (by norm_num) as ⟨c5, hc5, bc5'⟩
  have bc5 : c5.val < 2^114 := lt_of_lt_of_le bc5' (by norm_num)
  clear bc5'
  step with wide_spec ba2 ba41 as ⟨i23, hi23, bi23'⟩
  have bi23 : i23.val < 2^109 := lt_of_lt_of_le bi23' (by norm_num)
  clear bi23'
  rw [ha41, show a2.val * (a4.val * 2) = 2 * (a2.val * a4.val) by ring] at hi23
  step with wide_spec ba3 ba3 as ⟨i24, hi24, bi24'⟩
  have bi24 : i24.val < 2^112 := lt_of_lt_of_le bi24' (by norm_num)
  clear bi24'
  step with add128 bi23 bi24 (by norm_num) as ⟨i25, hi25, bi25'⟩
  have bi25 : i25.val < 2^113 := lt_of_lt_of_le bi25' (by norm_num)
  clear bi25'
  step with add128 bd7 bi25 (by norm_num) as ⟨d8, hd8, bd8'⟩
  have bd8 : d8.val < 2^114 := lt_of_lt_of_le bd8' (by norm_num)
  clear bd8'
  step with low_spec d8 as ⟨i26, hi26, bi26'⟩
  have bi26 : i26.val < 2^52 := lt_of_lt_of_le bi26' (by norm_num)
  clear bi26'
  step with wide_spec bi26 bi5 as ⟨i27, hi27, bi27'⟩
  have bi27 : i27.val < 2^89 := lt_of_lt_of_le bi27' (by norm_num)
  clear bi27'
  rw [hi5] at hi27
  step with add128 bc5 bi27 (by norm_num) as ⟨c6, hc6, bc6'⟩
  have bc6 : c6.val < 2^115 := lt_of_lt_of_le bc6' (by norm_num)
  clear bc6'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bd8 as ⟨d9, hd9, bd9'⟩
  have bd9 : d9.val < 2^63 := lt_of_lt_of_le bd9' (by norm_num)
  clear bd9'
  step with low_spec c6 as ⟨r1, hr1, br1'⟩
  have br1 : r1.val < 2^52 := lt_of_lt_of_le br1' (by norm_num)
  clear br1'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc6 as ⟨c7, hc7, bc7'⟩
  have bc7 : c7.val < 2^64 := lt_of_lt_of_le bc7' (by norm_num)
  clear bc7'
  step with wide_spec bi ba2 as ⟨i28, hi28, bi28'⟩
  have bi28 : i28.val < 2^113 := lt_of_lt_of_le bi28' (by norm_num)
  clear bi28'
  rw [hi, show a0.val * 2 * a2.val = 2 * (a0.val * a2.val) by ring] at hi28
  step with wide_spec ba1 ba1 as ⟨i29, hi29, bi29'⟩
  have bi29 : i29.val < 2^112 := lt_of_lt_of_le bi29' (by norm_num)
  clear bi29'
  step with add128 bi28 bi29 (by norm_num) as ⟨i30, hi30, bi30'⟩
  have bi30 : i30.val < 2^114 := lt_of_lt_of_le bi30' (by norm_num)
  clear bi30'
  step with add128 bc7 bi30 (by norm_num) as ⟨c8, hc8, bc8'⟩
  have bc8 : c8.val < 2^115 := lt_of_lt_of_le bc8' (by norm_num)
  clear bc8'
  step with wide_spec ba3 ba41 as ⟨i31, hi31, bi31'⟩
  have bi31 : i31.val < 2^109 := lt_of_lt_of_le bi31' (by norm_num)
  clear bi31'
  rw [ha41, show a3.val * (a4.val * 2) = 2 * (a3.val * a4.val) by ring] at hi31
  step with add128 bd9 bi31 (by norm_num) as ⟨d10, hd10, bd10'⟩
  have bd10 : d10.val < 2^110 := lt_of_lt_of_le bd10' (by norm_num)
  clear bd10'
  step with cast64 d10 as ⟨i32, hi32, bi32'⟩
  have bi32 : i32.val < 2^64 := lt_of_lt_of_le bi32' (by norm_num)
  clear bi32'
  step with wide_spec bi5 bi32 as ⟨i33, hi33, bi33'⟩
  have bi33 : i33.val < 2^101 := lt_of_lt_of_le bi33' (by norm_num)
  clear bi33'
  rw [hi5] at hi33
  step with add128 bc8 bi33 (by norm_num) as ⟨c9, hc9, bc9'⟩
  have bc9 : c9.val < 2^116 := lt_of_lt_of_le bc9' (by norm_num)
  clear bc9'
  step with shr128 (k := 64) (s := 64#i32) (by rfl) (by norm_num) bd10 as ⟨d11, hd11, bd11'⟩
  have bd11 : d11.val < 2^47 := lt_of_lt_of_le bd11' (by norm_num)
  clear bd11'
  step with low_spec c9 as ⟨r2, hr2, br2'⟩
  have br2 : r2.val < 2^52 := lt_of_lt_of_le br2' (by norm_num)
  clear br2'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc9 as ⟨c10, hc10, bc10'⟩
  have bc10 : c10.val < 2^65 := lt_of_lt_of_le bc10' (by norm_num)
  clear bc10'
  step with shl64_exact (k := 12) (s := 12#i32) (by rfl) (by norm_num) bi5 (by norm_num) as ⟨i34, hi34, bi34'⟩
  have bi34 : i34.val < 2^49 := lt_of_lt_of_le bi34' (by norm_num)
  clear bi34'
  rw [hi5] at hi34
  step with cast64_exact bd11 (by norm_num) as ⟨i35, hi35, bi35'⟩
  have bi35 : i35.val < 2^47 := lt_of_lt_of_le bi35' (by norm_num)
  clear bi35'
  step with wide_spec bi34 bi35 as ⟨i36, hi36, bi36'⟩
  have bi36 : i36.val < 2^96 := lt_of_lt_of_le bi36' (by norm_num)
  clear bi36'
  rw [hi34] at hi36
  step with cast128 bt3 as ⟨i37, hi37, bi37'⟩
  have bi37 : i37.val < 2^52 := lt_of_lt_of_le bi37' (by norm_num)
  clear bi37'
  step with add128 bi36 bi37 (by norm_num) as ⟨i38, hi38, bi38'⟩
  have bi38 : i38.val < 2^97 := lt_of_lt_of_le bi38' (by norm_num)
  clear bi38'
  step with add128 bc10 bi38 (by norm_num) as ⟨c11, hc11, bc11'⟩
  have bc11 : c11.val < 2^98 := lt_of_lt_of_le bc11' (by norm_num)
  clear bc11'
  step with low_spec c11 as ⟨r3, hr3, br3'⟩
  have br3 : r3.val < 2^52 := lt_of_lt_of_le br3' (by norm_num)
  clear br3'
  step with shr128 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bc11 as ⟨c12, hc12, bc12'⟩
  have bc12 : c12.val < 2^47 := lt_of_lt_of_le bc12' (by norm_num)
  clear bc12'
  step with cast128 bt41 as ⟨i39, hi39, bi39'⟩
  have bi39 : i39.val < 2^48 := lt_of_lt_of_le bi39' (by norm_num)
  clear bi39'
  step with add128 bc12 bi39 (by norm_num) as ⟨c13, hc13, bc13'⟩
  have bc13 : c13.val < 2^49 := lt_of_lt_of_le bc13' (by norm_num)
  clear bc13'
  step with cast64_exact bc13 (by norm_num) as ⟨i40, hi40, bi40'⟩
  have bi40 : i40.val < 2^49 := lt_of_lt_of_le bi40' (by norm_num)
  clear bi40'
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨br0, br1, br2, br3, bi40⟩, ?_⟩
  unfold Cong
  rw [val52_make5]
  apply cast_fold _ _
    (2^160 * i4.val + 2^224 * i13.val + u0.val + 2^56 * i26.val + 2^108 * i32.val + 2^172 * i35.val)
  rw [val52_make5]
  have ec : c.val = i4.val + 2^64 * c1.val := by
    rw [hi4, hc1]; exact (Nat.mod_add_div _ _).symm
  have ed1 : d1.val = t3.val + 2^52 * d2.val := by
    rw [ht3, hd2]; exact (Nat.mod_add_div _ _).symm
  have ed4 : d4.val = t4.val + 2^52 * d5.val := by
    rw [ht4, hd5]; exact (Nat.mod_add_div _ _).symm
  have et4 : t4.val = t41.val + 2^48 * tx.val := by
    rw [ht41, htx]; exact (Nat.mod_add_div _ _).symm
  have ed6 : d6.val = i19.val + 2^52 * d7.val := by
    rw [hi19, hd7]; exact (Nat.mod_add_div _ _).symm
  have ec3 : c3.val = r0.val + 2^52 * c4.val := by
    rw [hr0, hc4]; exact (Nat.mod_add_div _ _).symm
  have ed8 : d8.val = i26.val + 2^52 * d9.val := by
    rw [hi26, hd9]; exact (Nat.mod_add_div _ _).symm
  have ec6 : c6.val = r1.val + 2^52 * c7.val := by
    rw [hr1, hc7]; exact (Nat.mod_add_div _ _).symm
  have ed10 : d10.val = i32.val + 2^64 * d11.val := by
    rw [hi32, hd11]; exact (Nat.mod_add_div _ _).symm
  have ec9 : c9.val = r2.val + 2^52 * c10.val := by
    rw [hr2, hc10]; exact (Nat.mod_add_div _ _).symm
  have ec11 : c11.val = r3.val + 2^52 * c12.val := by
    rw [hr3, hc12]; exact (Nat.mod_add_div _ _).symm
  have zhi1 := congrArg (Nat.cast : ℕ → ℤ) hi1
  have zhi3 := congrArg (Nat.cast : ℕ → ℤ) hi3
  have zhd := congrArg (Nat.cast : ℕ → ℤ) hd
  have zhc := congrArg (Nat.cast : ℕ → ℤ) hc
  have zhi6 := congrArg (Nat.cast : ℕ → ℤ) hi6
  have zhd1 := congrArg (Nat.cast : ℕ → ℤ) hd1
  have zhi7 := congrArg (Nat.cast : ℕ → ℤ) hi7
  have zhi8 := congrArg (Nat.cast : ℕ → ℤ) hi8
  have zhi9 := congrArg (Nat.cast : ℕ → ℤ) hi9
  have zhi10 := congrArg (Nat.cast : ℕ → ℤ) hi10
  have zhi11 := congrArg (Nat.cast : ℕ → ℤ) hi11
  have zhd3 := congrArg (Nat.cast : ℕ → ℤ) hd3
  have zhi13 := congrArg (Nat.cast : ℕ → ℤ) hi13
  have zhi14 := congrArg (Nat.cast : ℕ → ℤ) hi14
  have zhd4 := congrArg (Nat.cast : ℕ → ℤ) hd4
  have zhc2 := congrArg (Nat.cast : ℕ → ℤ) hc2
  have zhi15 := congrArg (Nat.cast : ℕ → ℤ) hi15
  have zhi17 := congrArg (Nat.cast : ℕ → ℤ) hi17
  have zhi18 := congrArg (Nat.cast : ℕ → ℤ) hi18
  have zhd6 := congrArg (Nat.cast : ℕ → ℤ) hd6
  have zhi20 := congrArg (Nat.cast : ℕ → ℤ) hi20
  have zhu0 := congrArg (Nat.cast : ℕ → ℤ) hu0
  have zhi21 := congrArg (Nat.cast : ℕ → ℤ) hi21
  have zhc3 := congrArg (Nat.cast : ℕ → ℤ) hc3
  have zhi22 := congrArg (Nat.cast : ℕ → ℤ) hi22
  have zhc5 := congrArg (Nat.cast : ℕ → ℤ) hc5
  have zhi23 := congrArg (Nat.cast : ℕ → ℤ) hi23
  have zhi24 := congrArg (Nat.cast : ℕ → ℤ) hi24
  have zhi25 := congrArg (Nat.cast : ℕ → ℤ) hi25
  have zhd8 := congrArg (Nat.cast : ℕ → ℤ) hd8
  have zhi27 := congrArg (Nat.cast : ℕ → ℤ) hi27
  have zhc6 := congrArg (Nat.cast : ℕ → ℤ) hc6
  have zhi28 := congrArg (Nat.cast : ℕ → ℤ) hi28
  have zhi29 := congrArg (Nat.cast : ℕ → ℤ) hi29
  have zhi30 := congrArg (Nat.cast : ℕ → ℤ) hi30
  have zhc8 := congrArg (Nat.cast : ℕ → ℤ) hc8
  have zhi31 := congrArg (Nat.cast : ℕ → ℤ) hi31
  have zhd10 := congrArg (Nat.cast : ℕ → ℤ) hd10
  have zhi33 := congrArg (Nat.cast : ℕ → ℤ) hi33
  have zhc9 := congrArg (Nat.cast : ℕ → ℤ) hc9
  have zhi35 := congrArg (Nat.cast : ℕ → ℤ) hi35
  have zhi36 := congrArg (Nat.cast : ℕ → ℤ) hi36
  have zhi37 := congrArg (Nat.cast : ℕ → ℤ) hi37
  have zhi38 := congrArg (Nat.cast : ℕ → ℤ) hi38
  have zhc11 := congrArg (Nat.cast : ℕ → ℤ) hc11
  have zhi39 := congrArg (Nat.cast : ℕ → ℤ) hi39
  have zhc13 := congrArg (Nat.cast : ℕ → ℤ) hc13
  have zhi40 := congrArg (Nat.cast : ℕ → ℤ) hi40
  have zec := congrArg (Nat.cast : ℕ → ℤ) ec
  have zed1 := congrArg (Nat.cast : ℕ → ℤ) ed1
  have zed4 := congrArg (Nat.cast : ℕ → ℤ) ed4
  have zet4 := congrArg (Nat.cast : ℕ → ℤ) et4
  have zed6 := congrArg (Nat.cast : ℕ → ℤ) ed6
  have zec3 := congrArg (Nat.cast : ℕ → ℤ) ec3
  have zed8 := congrArg (Nat.cast : ℕ → ℤ) ed8
  have zec6 := congrArg (Nat.cast : ℕ → ℤ) ec6
  have zed10 := congrArg (Nat.cast : ℕ → ℤ) ed10
  have zec9 := congrArg (Nat.cast : ℕ → ℤ) ec9
  have zec11 := congrArg (Nat.cast : ℕ → ℤ) ec11
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi1 zhi3 zhd zhc zhi6
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhd1 zhi7 zhi8 zhi9 zhi10
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi11 zhd3 zhi13 zhi14 zhd4
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhc2 zhi15 zhi17 zhi18 zhd6
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi20 zhu0 zhi21 zhc3 zhi22
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhc5 zhi23 zhi24 zhi25 zhd8
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi27 zhc6 zhi28 zhi29 zhi30
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhc8 zhi31 zhd10 zhi33 zhc9
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi35 zhi36 zhi37 zhi38 zhc11
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zhi39 zhc13 zhi40 zec zed1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zed4 zet4 zed6 zec3 zed8
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at zec6 zed10 zec9 zec11
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (2^156) * zhi1 + (2^156) * zhi3 + (2^156) * zhd + (2^416) * zhc + (2^156) *
    zhi6 + (2^156) * zhd1 + (2^208) * zhi7 + (2^208) * zhi8 + (2^208) * zhi9 + (2^208) * zhi10 +
    (2^208) * zhi11 + (2^208) * zhd3 + (2^480) * zhi13 + (2^208) * zhi14 + (2^208) * zhd4 + (1) *
    zhc2 + (2^260) * zhi15 + (2^260) * zhi17 + (2^260) * zhi18 + (2^260) * zhd6 + (2^256) * zhi20
    + (2^256) * zhu0 + (1) * zhi21 + (1) * zhc3 + (2^52) * zhi22 + (2^52) * zhc5 + (2^312) *
    zhi23 + (2^312) * zhi24 + (2^312) * zhi25 + (2^312) * zhd8 + (2^52) * zhi27 + (2^52) * zhc6 +
    (2^104) * zhi28 + (2^104) * zhi29 + (2^104) * zhi30 + (2^104) * zhc8 + (2^364) * zhi31 +
    (2^364) * zhd10 + (2^104) * zhi33 + (2^104) * zhc9 + (2^428) * zhi35 + (2^156) * zhi36 +
    (2^156) * zhi37 + (2^156) * zhi38 + (2^156) * zhc11 + (2^208) * zhi39 + (2^208) * zhc13 +
    (2^208) * zhi40 + (-2^416) * zec + (-2^156) * zed1 + (-2^208) * zed4 + (-2^208) * zet4 +
    (-2^260) * zed6 + (-1) * zec3 + (-2^312) * zed8 + (-2^52) * zec6 + (-2^364) * zed10 +
    (-2^104) * zec9 + (-2^156) * zec11

end ecc_k256
