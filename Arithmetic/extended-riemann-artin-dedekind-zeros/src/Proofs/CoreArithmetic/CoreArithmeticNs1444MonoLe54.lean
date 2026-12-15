module
public import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs308.CoreArithmeticNs1444

open AnalyticZeroFree ArtinDedekindLSeries

variable {C₀ C ArtinGaloisNs2926 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : CoreArithmeticNs3364} {h ε Θ : ℝ} {n κ ArtinGaloisNs2082 N : ℕ}
  (H : CoreArithmeticNs1444 C₀ C ArtinGaloisNs2926 ϑ B K ce x sc h ε Θ n κ ArtinGaloisNs2082 N)
include H

theorem mono_le_lem_54 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9)) ≤
    sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.complex_analytic_le_lem_62
  have hn := H.core_arithmetic_le_lem_838
  have hl := H.log_exp_le_lem_164
  have hε0 := H.core_arithmetic_le_lem_2
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.log_le_lem_970]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have core_arithmetic_eq_lem_23628 : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.core_arithmetic_le_lem_1088
    have hr1 := H.sum_le_lem_790
    rw [H.artin_galois_prop_of_inf_place_lem, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.core_arithmetic_le_lem_538 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have h_le_hyp_3298 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h_le_hyp_3298
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * ConvexMeasureNs1482.tendstoDef sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * ConvexMeasureNs1482.tendstoDef sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.log_abs_le_lem_178 hC.le)
            (mul_nonneg hC.le H.convex_measure_le_lem_1566) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * ConvexMeasureNs1482.tendstoDef sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold sqrtDef; ring

theorem log_sqrt_le_lem_44 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.complex_analytic_le_lem_62
  have hn := H.core_arithmetic_le_lem_838
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.core_arithmetic_le_lem_6612
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * ConvexMeasureNs1482.tendstoDef sc 9 := mul_nonneg H.hC.le H.convex_measure_le_lem_1566
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.core_arithmetic_le_lem_3592]) _)
  linarith

theorem polynomial_rings_le_lem : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith [H.core_arithmetic_le_lem_2842]
  have hC := H.hC
  have hk := H.complex_analytic_le_lem_62
  have hn := H.core_arithmetic_le_lem_838
  have hl := H.log_exp_le_lem_164
  have hN := H.ideal_norm_ideal_le_of_prime_spectrum_lem_56
  have h3 : 0 < absDef_150 C₀ ArtinGaloisNs2926 := by unfold absDef_150; have := abs_nonneg ArtinGaloisNs2926; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le infPlaceFinPlaceDiscrDef) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n))) ≤
      C * absDef_150 C₀ ArtinGaloisNs2926 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (absDef_150 C₀ ArtinGaloisNs2926 * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.log_le_lem_1582 hP
      _ = C * absDef_150 C₀ ArtinGaloisNs2926 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.log_le_lem_270.trans (le_mul_of_one_le_right infPlaceFinPlaceDiscrDef hW)
  have IsConvexMeasureExistsPred82 : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg infPlaceFinPlaceDiscrDef (by linarith)
  have hc : C * absDef_150 C₀ ArtinGaloisNs2926 + 1 ≤ coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 := by unfold coreArithmeticDef_2688; nlinarith [sq_nonneg (sqrtDef C₀ C)]
  calc _ ≤ C * absDef_150 C₀ ArtinGaloisNs2926 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * absDef_150 C₀ ArtinGaloisNs2926 + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc IsConvexMeasureExistsPred82
    _ = _ := by ring

theorem log_le_lem_370 : absDef_530 C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.val_fld_2606.le
  have det_eq_lem_132 := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ absDef_530 C₀ C ϑ B := by
    unfold absDef_530 sqrtDef; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := H.core_arithmetic_le_lem_538.le
  have diff_on_diff_exists_lem_8 : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div core_arithmetic_le_lem_1142 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * absDef_530 C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.prop_fld_1452; nlinarith
  calc absDef_530 C₀ C ϑ B * Real.log n ≤ absDef_530 C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h4
    _ = (2 * absDef_530 C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt core_arithmetic_le_lem_1142

theorem core_arithmetic_eventually_lem_2 : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.ideal_norm_ideal_le_of_prime_spectrum_lem_56
  have hn := H.core_arithmetic_le_lem_838
  have hk := H.complex_analytic_le_lem_62
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have prop_fld_1538 : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul prop_fld_1538]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.log_le_lem_978 (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have h_mem_hyp_2608 : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have h_ideal_eq_hyp_24 : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.core_arithmetic_le_lem_3592 (by norm_num)
    nlinarith
  have h_le_hyp_1724 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.core_arithmetic_le_lem_3592]) _)
  have h2 : 0 ≤ sqrtDef C₀ C := by unfold sqrtDef; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9)) ≤
      sqrtDef C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.mono_le_lem_54.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl h_mem_hyp_2608) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul h_ideal_eq_hyp_24 (by linarith) (by linarith) h_mem_hyp_2608
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) h_mem_hyp_2608) (by linarith : (0 : ℝ) ≤ n - 1)]
  have h_eq_hyp_1326 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (sqrtDef C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg H.core_arithmetic_le_lem_3592
  have hK : 10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (sqrtDef C₀ C + C + 1) := by linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log n := by linarith [H.log_exp_le_lem_164]
    calc 10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T ≤ 10 * (sqrtDef C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.log_abs_le_lem_82 hp
      _ ≤ 10 * (sqrtDef C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = absDef_530 C₀ C ϑ B * Real.log n := by unfold absDef_530; ring
      _ ≤ n := H.log_le_lem_370
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((sqrtDef C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_1326 (by linarith)
    _ = (10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) h_mem_hyp_2608)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem core_arithmetic_le_lem_4212 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.core_arithmetic_le_lem_3592
  have val_fld_2864 : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.core_arithmetic_le_lem_4250, H.ideal_norm_ideal_le_of_prime_spectrum_lem_56]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have matrix_linear_eq_lem_9940 : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have val_fld_5610 : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.core_arithmetic_le_lem_5154]) H.core_arithmetic_le_lem_2542 (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right val_fld_5610 hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := matrix_linear_eq_lem_9940.symm

theorem exp_norm_le_of_coeff_deg_lem : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9)) ≤
    Real.sqrt (coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.mono_le_lem_54.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ sqrtDef C₀ C := by unfold sqrtDef; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log n := by linarith [H.log_exp_le_lem_164]
  have h_step_hyp_61424 : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) h_ne_zero_hyp_608
  have h3 : 0 < absDef_150 C₀ ArtinGaloisNs2926 := by unfold absDef_150; have := abs_nonneg ArtinGaloisNs2926; linarith [H.hC₀]
  have hc : sqrtDef C₀ C ^ 2 ≤ coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 := by
    unfold coreArithmeticDef_2688; have := mul_pos hC h3; linarith
  calc sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (sqrtDef C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc h_step_hyp_61424)
    _ = _ := by congr 1; ring

theorem sqrt_le_lem_104 : (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.complex_analytic_le_lem_62
  have hn := H.core_arithmetic_le_lem_838
  have hC := H.hC
  have hε0 := H.core_arithmetic_le_lem_2
  have hr := H.core_arithmetic_le_lem_1088
  have hr1 := H.sum_le_lem_790
  have heq := H.artin_galois_prop_of_inf_place_lem
  have prop_fld_2238 := H.prop_fld_2238
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have h_le_hyp_3310 : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_le_hyp_3310 hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.core_arithmetic_le_lem_1232]
  have h_le_hyp_8176 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.core_arithmetic_le_lem_538 4
  have h_norm_lt_hyp_12 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le h_le_hyp_8176.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_le_hyp_8176 (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right prop_fld_2238 (mul_pos (pow_pos H.core_arithmetic_le_lem_538 3) hr).le
    nlinarith
  have h_le_hyp_11468 : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos h_le_hyp_8176 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have core_arithmetic_ne_zero_lem_70 : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right prop_fld_2238 hr.le
    have matrix_linear_le_lem_512 : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right h_le_hyp_11468 hr.le
    linarith
  have mvpoly_poly_eq_lem_1986 : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [h_norm_lt_hyp_12]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have polynomial_rings_eq_lem_4406 : C * ConvexMeasureNs1482.tendstoDef sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * ConvexMeasureNs1482.tendstoDef sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.log_abs_le_lem_178 hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs308.CoreArithmeticNs1444
