module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs952

theorem core_arithmetic_prop_of_sqrt_sum_lem {ι : Type} (S : Finset ι) (wt matrix_linear_le_lem_2338 : ι → ℝ) {T β N z ε artinGaloisDef_1328 absDef_436 E₀ h_le_hyp_11736 : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (prop_fld_2202 : 1 ≤ artinGaloisDef_1328) (h_lt_hyp_1864 : artinGaloisDef_1328 ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (h_le_hyp_4190 : 1 ≤ h_le_hyp_11736) (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ p ∈ S, 0 ≤ matrix_linear_le_lem_2338 p)
    (h_le_hyp_2456 : 0 ≤ E₀) (h_step_hyp_40588 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (h_le_hyp_11736 * N)) (h_step_hyp_56574 : 0 ≤ absDef_436)
    (h_step_hyp_57022 : absDef_436 ≤ ∑ p ∈ S, wt p * (min (matrix_linear_le_lem_2338 p) (β * T) * Real.sqrt (h_le_hyp_11736 * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * absDef_436 + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + 1 / T ^ 20) * Real.sqrt (h_le_hyp_11736 * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * absDef_436 ≤
      N * ∑ p ∈ S, wt p * (h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * Real.sqrt z + β / T ^ 3)) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328 := by linarith
  have h_eq_hyp_720 : artinGaloisDef_1328 ^ 2 ≤ T := (pow_le_pow_right₀ prop_fld_2202 (by norm_num : 2 ≤ 10)).trans h_lt_hyp_1864
  have h_le_hyp_7276 : artinGaloisDef_1328 ≤ T := by
    have : artinGaloisDef_1328 ≤ artinGaloisDef_1328 ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ h_le_hyp_11736 * N := by nlinarith
  have h_le_hyp_10726 : 0 ≤ h_le_hyp_11736 * N := by linarith
  have polynomial_rings_lt_lem_106 : 1 ≤ Real.sqrt (h_le_hyp_11736 * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have matrix_linear_eq_lem_2406 : Real.sqrt (h_le_hyp_11736 * N) ^ 2 = h_le_hyp_11736 * N := Real.sq_sqrt h_le_hyp_10726
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have h_sum_hyp_338 : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq val_fld_2864.le
  have hsq : Real.sqrt (h_le_hyp_11736 * N * z) = Real.sqrt (h_le_hyp_11736 * N) * Real.sqrt z := Real.sqrt_mul h_le_hyp_10726 z
  rw [hsq] at h_step_hyp_57022
  rw [one_div]
  have h_mem_hyp_2734 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ val_fld_5822 hk
  have h_le_hyp_5434 : 1 ≤ T ^ k := one_le_pow₀ val_fld_5822
  have h_le_hyp_11598 : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) h_mem_hyp_2734 5
  have h_le_hyp_10458 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ h_le_hyp_5434 (by norm_num)
  have h_mem_hyp_2596 : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_11598
  have h_deriv_hyp_24 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_10458
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have prop_fld_1244 : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (h_le_hyp_11736 * N) with h_step_hyp_7092
  set s := Real.sqrt z with h_step_hyp_21154
  set u := (T ^ 20)⁻¹ with h_step_hyp_27284
  set F := ((T ^ k) ^ 5)⁻¹ with h_step_hyp_26032
  set δ := ((T ^ k) ^ 20)⁻¹ with h_step_hyp_17576
  have ha0 : 0 ≤ a := by linarith
  have h_step_hyp_27294 : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have core_arithmetic_eq_lem_23628 : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right h_step_hyp_27294 core_arithmetic_eq_lem_23628
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F ≤ 430 * T * u := by
    have e1 : artinGaloisDef_1328 * δ ≤ T * u := mul_le_mul h_le_hyp_7276 (h_deriv_hyp_24.trans h_mem_hyp_2596) prop_fld_1244 val_fld_2864.le
    have e2 : artinGaloisDef_1328 ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right h_eq_hyp_720 hu0.le
    have matrix_linear_eq_lem_9940 : artinGaloisDef_1328 * F ≤ T * u := mul_le_mul h_le_hyp_7276 h_mem_hyp_2596 hF0 val_fld_2864.le
    linarith
  have h_step_hyp_61424 : 0 ≤ 340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F := by
    have := mul_nonneg h_step_hyp_40126 prop_fld_1244
    have := mul_nonneg (sq_nonneg artinGaloisDef_1328) hu0.le
    have := mul_nonneg h_step_hyp_40126 hF0
    linarith
  have h_le_hyp_13834 : (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 5 ≤ 1 := by
    calc (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have h_le_hyp_2582 : (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 2 * T ^ 3
        = (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 5 := by ring
      _ ≤ 1 := h_le_hyp_13834
  have h_le_hyp_5738 : 30 * δ + 80 * artinGaloisDef_1328 ^ 2 * u * a + 310 * artinGaloisDef_1328 * δ + 10 * artinGaloisDef_1328 * E₀ ≤
      (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * a := by
    have r1 := mul_nonneg prop_fld_1244 (sub_nonneg.2 prop_fld_2202)
    have r2 := mul_nonneg (mul_nonneg h_step_hyp_40126 prop_fld_1244) (sub_nonneg.2 polynomial_rings_lt_lem_106)
    have matrix_linear_le_lem_238 : artinGaloisDef_1328 * E₀ ≤ artinGaloisDef_1328 * (F * a) := mul_le_mul_of_nonneg_left h_step_hyp_40588 h_step_hyp_40126
    nlinarith
  have h_abs_hyp_36 : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ matrix_linear_le_lem_2338 p → m ≤ β * T →
      (30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 matrix_linear_eq_zero_lem_508
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * artinGaloisDef_1328 ^ 2 * ε * (h_le_hyp_11736 * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) h_le_hyp_10726) hs0
    have PolynomialRingsNs244 : 80 * artinGaloisDef_1328 ^ 2 * ε * a * (m * (a * s)) ≤ N * h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s) := by
      calc 80 * artinGaloisDef_1328 ^ 2 * ε * a * (m * (a * s)) = (80 * artinGaloisDef_1328 ^ 2 * ε * (h_le_hyp_11736 * N) * s) * m := by
            rw [← matrix_linear_eq_lem_2406]; ring
        _ ≤ (80 * artinGaloisDef_1328 ^ 2 * ε * (h_le_hyp_11736 * N) * s) * matrix_linear_le_lem_2338 p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s) := by ring
    have h_mem_hyp_3552 : 0 ≤ β * T := mul_nonneg hβ val_fld_2864.le
    have BinaryPolynomial : (30 * δ + 80 * artinGaloisDef_1328 ^ 2 * u * a + 310 * artinGaloisDef_1328 * δ + 10 * artinGaloisDef_1328 * E₀) * (m * (a * s)) ≤
        N * h_le_hyp_11736 * (β / T ^ 3) := by
      calc (30 * δ + 80 * artinGaloisDef_1328 ^ 2 * u * a + 310 * artinGaloisDef_1328 * δ + 10 * artinGaloisDef_1328 * E₀) * (m * (a * s))
          ≤ ((340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right h_le_hyp_5738 hmas
        _ = (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * (h_le_hyp_11736 * N) * (m * s) := by
            rw [← matrix_linear_eq_lem_2406]; ring
        _ ≤ (340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * (h_le_hyp_11736 * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul matrix_linear_eq_zero_lem_508 h_sum_hyp_338 hs0 h_mem_hyp_3552) (mul_nonneg h_step_hyp_61424 h_le_hyp_10726)
        _ = (h_le_hyp_11736 * N * β) * ((340 * artinGaloisDef_1328 * δ + 80 * artinGaloisDef_1328 ^ 2 * u + 10 * artinGaloisDef_1328 * F) * T ^ 2) := by ring
        _ ≤ (h_le_hyp_11736 * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left h_le_hyp_2582 (mul_nonneg h_le_hyp_10726 hβ)
        _ = N * h_le_hyp_11736 * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * artinGaloisDef_1328 ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * artinGaloisDef_1328 ^ 2 * u * a + 310 * artinGaloisDef_1328 * δ + 10 * artinGaloisDef_1328 * E₀) * (m * (a * s)) := by ring
      _ ≤ N * h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s) + N * h_le_hyp_11736 * (β / T ^ 3) := add_le_add PolynomialRingsNs244 BinaryPolynomial
      _ = N * (h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s + β / T ^ 3)) := by ring
  have val_fld_5594 : 0 ≤ 30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg h_step_hyp_40126 (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) h_step_hyp_40126) h2
    linarith
  calc 30 * δ * absDef_436 + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ) * absDef_436
      = (30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ)) * absDef_436 := by ring
    _ ≤ (30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (matrix_linear_le_lem_2338 p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left h_step_hyp_57022 val_fld_5594
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * artinGaloisDef_1328 * (2 * (4 * artinGaloisDef_1328 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (matrix_linear_le_lem_2338 p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact h_abs_hyp_36 p hp _ (le_min (polynomial_rings_eq_of_mvpoly_poly_lem_560 p hp) (mul_nonneg hβ val_fld_2864.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (h_le_hyp_11736 * (80 * artinGaloisDef_1328 ^ 2 * ε * matrix_linear_le_lem_2338 p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs952
