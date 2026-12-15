module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs2602

theorem exp_le_lem_590 {η MvpolyPolyStruct30 : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 50) (h_mem_hyp_58 : η⁻¹ ≤ MvpolyPolyStruct30) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * MvpolyPolyStruct30 * (1 - Real.exp (-η)) := by
  have matrix_linear_eq_lem_6442 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_eq_hyp_1590 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have h_lt_hyp_2108 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h_lt_hyp_2108 h_lt_hyp_1032.le
  have h_step_hyp_37286 : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have h_le_hyp_7086 : 1 ≤ MvpolyPolyStruct30 * η := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_58 h_lt_hyp_1032.le
    rwa [inv_mul_cancel₀ h_lt_hyp_1032.ne'] at this
  have h_le_hyp_4882 : 0 ≤ MvpolyPolyStruct30 := le_trans (inv_pos.mpr h_lt_hyp_1032).le h_mem_hyp_58
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h_step_hyp_37286 h_le_hyp_4882
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) h_lt_hyp_1032], by linarith⟩

theorem artin_galois_le_lem_3394 {x Z : ℝ} (hx : 0 ≤ x) (IsConvexMeasureExistsPred82 : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem core_arithmetic_le_lem_3110 {β MatrixLinearNs298 MvpolyPolyStruct30 k Or X U w : ℝ} (hβ : 0 < β) (h_measurable_hyp_14 : β ≤ MatrixLinearNs298) (h_le_hyp_776 : 1 ≤ MvpolyPolyStruct30) (hk : 0 ≤ k)
    (hU : 0 < U) (h_step_hyp_35968 : w ^ 8 = U) (h_step_hyp_61424 : 0 ≤ X) (h_det_hyp_82 : X ≤ β * MvpolyPolyStruct30 * U)
    (hOr : Or = k * MatrixLinearNs298 * X) :
    0 ≤ Or / (k * MatrixLinearNs298) ∧ Or / (k * MatrixLinearNs298) ≤ β * MvpolyPolyStruct30 * U ∧
      0 ≤ β * Or / (k * MatrixLinearNs298 ^ 2) ∧ β * Or / (k * MatrixLinearNs298 ^ 2) ≤ β * MvpolyPolyStruct30 * U ∧
      0 ≤ √(2 * Or / k) / MatrixLinearNs298 ∧ √(2 * Or / k) / MatrixLinearNs298 ≤ 2 * MvpolyPolyStruct30 * w ^ 4 := by
  have h_le_hyp_13260 : 0 < MatrixLinearNs298 := by linarith
  have h_le_hyp_4882 : 0 < MvpolyPolyStruct30 := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have core_arithmetic_exists_lem_758 : k ≠ 0 := hkp.ne'
    have h_step_hyp_18100 : MatrixLinearNs298 ≠ 0 := h_le_hyp_13260.ne'
    have witt_subspace_eq_lem_336 : Or / (k * MatrixLinearNs298) = X := by rw [hOr]; field_simp
    have core_arithmetic_exists_lem_182 : β * Or / (k * MatrixLinearNs298 ^ 2) = β * X / MatrixLinearNs298 := by rw [hOr]; field_simp
    have matrix_linear_ne_zero_lem_334 : 2 * Or / k = 2 * MatrixLinearNs298 * X := by rw [hOr]; field_simp
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334]
    refine ⟨h_step_hyp_61424, h_det_hyp_82, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ h_le_hyp_13260]
      have h1 := mul_le_mul_of_nonneg_left h_measurable_hyp_14 h_step_hyp_61424
      have h2 := mul_le_mul_of_nonneg_right h_det_hyp_82 h_le_hyp_13260.le
      linarith
    · rw [div_le_iff₀ h_le_hyp_13260, Real.sqrt_le_left (by positivity)]
      have e : (2 * MvpolyPolyStruct30 * w ^ 4 * MatrixLinearNs298) ^ 2 = 4 * MvpolyPolyStruct30 ^ 2 * MatrixLinearNs298 ^ 2 * U := by rw [← h_step_hyp_35968]; ring
      rw [e]
      have h1 : β * MvpolyPolyStruct30 * U ≤ MatrixLinearNs298 * MvpolyPolyStruct30 * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_measurable_hyp_14 h_le_hyp_4882.le) hU.le
      have h2 : MvpolyPolyStruct30 ≤ MvpolyPolyStruct30 ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ MatrixLinearNs298 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (h_det_hyp_82.trans h1) (by positivity : (0 : ℝ) ≤ 2 * MatrixLinearNs298)
      have h5 : 0 ≤ MatrixLinearNs298 ^ 2 * U * MvpolyPolyStruct30 ^ 2 := by positivity
      linarith

theorem core_arithmetic_prop_lem_1666 {β MvpolyPolyStruct30 s val_fld_6330 w t PolynomialRingsNs1260 h_step_hyp_45320 lo ny h_step_hyp_52440 h_norm_hyp_24 ε MatrixLinearNs1718 WittSubspaceNs1126 ComplexAnalyticNs164 : ℝ}
    (hβ : 0 < β) (h_le_hyp_776 : 1 ≤ MvpolyPolyStruct30) (hs0 : 0 < s) (hθ₀ : 0 ≤ val_fld_6330) (val_fld_4958 : val_fld_6330 + s < 1)
    (hw0 : 0 ≤ w) (huw : val_fld_6330 + s ≤ w ^ 4) (h_step_hyp_21354 : w ^ 4 ≤ w ^ 2) (core_arithmetic_exists_lem_718 : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (h_le_hyp_12778 : β ≤ 2 * MvpolyPolyStruct30 * ε) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ β * MvpolyPolyStruct30)
    (hPb : PolynomialRingsNs1260 ≤ MvpolyPolyStruct30 ^ 3) (h_le_hyp_7020 : h_step_hyp_45320 ≤ MvpolyPolyStruct30 ^ 3)
    (hlo : h_step_hyp_45320 * lo ≤ β * MvpolyPolyStruct30) (h_eq_hyp_786 : 0 ≤ ny) (hny : ny ≤ MvpolyPolyStruct30) (h_le_hyp_9282 : 0 ≤ h_step_hyp_52440) (h_ne_zero_hyp_980 : h_step_hyp_52440 ≤ MvpolyPolyStruct30)
    (h_norm_lt_hyp_62 : h_norm_hyp_24 ≤ 2 * MvpolyPolyStruct30) (h_le_hyp_658 : 0 ≤ MatrixLinearNs1718) (h_le_hyp_6112 : MatrixLinearNs1718 ≤ β * MvpolyPolyStruct30 * (val_fld_6330 + s))
    (h_le_hyp_4382 : WittSubspaceNs1126 ≤ β * MvpolyPolyStruct30 * (val_fld_6330 + s)) (h_le_hyp_14600 : 0 ≤ ComplexAnalyticNs164) (h_le_hyp_2782 : ComplexAnalyticNs164 ≤ 2 * MvpolyPolyStruct30 * w ^ 4) :
    t * val_fld_6330 + PolynomialRingsNs1260 * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * h_step_hyp_52440 + ε * ny) +
        h_norm_hyp_24 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * s ^ 20 + MatrixLinearNs1718) + β * (ny + 1) * s ^ 8 + WittSubspaceNs1126 +
            t * h_step_hyp_52440 * (4 * s ^ 9 + ComplexAnalyticNs164))) ≤
      ε * (100 * MvpolyPolyStruct30 ^ 6 * w) := by
  have h_le_hyp_4882 : 0 < MvpolyPolyStruct30 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have artin_galois_eq_lem_9628 : s ≤ val_fld_6330 + s := by linarith
  have h_le_hyp_5706 : val_fld_6330 ≤ val_fld_6330 + s := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ val_fld_6330 + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans artin_galois_eq_lem_9628
  have IsConvexMeasureExistsPred82 : ∀ m n : ℕ, m ≤ n → MvpolyPolyStruct30 ^ m ≤ MvpolyPolyStruct30 ^ n := fun m n h => pow_le_pow_right₀ h_le_hyp_776 h
  have h_le_hyp_6554 : 0 ≤ β * (val_fld_6330 + s) := by positivity
  have h_eq_hyp_8038 : val_fld_6330 + s ≤ w := huw.trans (h_step_hyp_21354.trans core_arithmetic_exists_lem_718)
  have mvpoly_poly_eq_lem_1986 : t * val_fld_6330 ≤ 2 * MvpolyPolyStruct30 ^ 2 * ε * (val_fld_6330 + s) := by
    have a := mul_le_mul ht h_le_hyp_5706 hθ₀ (by positivity : 0 ≤ β * MvpolyPolyStruct30)
    have b := mul_le_mul_of_nonneg_right h_le_hyp_12778 (by positivity : 0 ≤ MvpolyPolyStruct30 * (val_fld_6330 + s))
    linarith
  have h_eq_zero_hyp_148 : 20 * β * s ^ 20 ≤ 20 * β * (val_fld_6330 + s) :=
    mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 20 (by norm_num)) (by positivity)
  have polynomial_rings_eq_lem_4406 : PolynomialRingsNs1260 * (20 * β * s ^ 20) ≤ 40 * MvpolyPolyStruct30 ^ 4 * ε * (val_fld_6330 + s) := by
    have b := mul_le_mul hPb h_eq_zero_hyp_148 (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right h_le_hyp_12778 (by positivity : 0 ≤ 20 * MvpolyPolyStruct30 ^ 3 * (val_fld_6330 + s))
    linarith
  have h_le_hyp_3230 : t * h_step_hyp_52440 ≤ 2 * MvpolyPolyStruct30 ^ 3 * ε := by
    have a := mul_le_mul ht h_ne_zero_hyp_980 h_le_hyp_9282 (by positivity)
    have b := mul_le_mul_of_nonneg_right h_le_hyp_12778 (by positivity : 0 ≤ MvpolyPolyStruct30 * MvpolyPolyStruct30)
    linarith
  have polynomial_rings_eq_lem_3516 : 4 * s ^ 9 * (t * h_step_hyp_52440 + ε * ny) ≤ 12 * MvpolyPolyStruct30 ^ 3 * ε * (val_fld_6330 + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 1 3 (by norm_num)) hε0.le
    have e : t * h_step_hyp_52440 + ε * ny ≤ 3 * MvpolyPolyStruct30 ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (val_fld_6330 + s) by linarith [deriv_coeff_nat_deg_le_lem_6 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have matrix_linear_mem_lem_2394 : h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * s ^ 20 + MatrixLinearNs1718) + β * (ny + 1) * s ^ 8 + WittSubspaceNs1126 ≤
      50 * MvpolyPolyStruct30 ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo h_le_hyp_5706 hθ₀ (by positivity : 0 ≤ β * MvpolyPolyStruct30)
    have a2 := mul_le_mul h_le_hyp_7020 h_eq_zero_hyp_148 (by positivity) (by positivity)
    have a3 := mul_le_mul h_le_hyp_7020 h_le_hyp_6112 h_le_hyp_658 (by positivity)
    have polynomial_rings_le_lem_1128 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ MvpolyPolyStruct30 + 1) hβ.le)
      (deriv_coeff_nat_deg_le_lem_6 8 (by norm_num)) (by positivity) (by positivity)
    have matrix_linear_mem_lem_1776 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 1 4 (by norm_num)) h_le_hyp_6554
    have matrix_linear_mem_lem_616 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 3 4 (by norm_num)) h_le_hyp_6554
    have z0 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 0 4 (by norm_num)) h_le_hyp_6554
    have h_le_hyp_6742 : h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * s ^ 20 + MatrixLinearNs1718) + β * (ny + 1) * s ^ 8 + WittSubspaceNs1126 ≤
        25 * MvpolyPolyStruct30 ^ 4 * (β * (val_fld_6330 + s)) := by simp only [pow_zero, pow_one] at z0 matrix_linear_mem_lem_1776; linarith
    have c := mul_le_mul_of_nonneg_right h_le_hyp_12778 (by positivity : 0 ≤ 25 * MvpolyPolyStruct30 ^ 4 * (val_fld_6330 + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * MvpolyPolyStruct30 ^ 5 * ε)
    linarith
  have matrix_linear_le_lem_238 : t * h_step_hyp_52440 * (4 * s ^ 9 + ComplexAnalyticNs164) ≤ 12 * MvpolyPolyStruct30 ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + ComplexAnalyticNs164 ≤ 6 * MvpolyPolyStruct30 * w ^ 4 := by
      have := deriv_coeff_nat_deg_le_lem_6 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right h_le_hyp_776 (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul h_le_hyp_3230 a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * MvpolyPolyStruct30 * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ MvpolyPolyStruct30 + 1) (deriv_coeff_nat_deg_le_lem_6 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right h_le_hyp_776 (by positivity : 0 ≤ val_fld_6330 + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * MvpolyPolyStruct30)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * s ^ 20 + MatrixLinearNs1718) + β * (ny + 1) * s ^ 8 + WittSubspaceNs1126 +
        t * h_step_hyp_52440 * (4 * s ^ 9 + ComplexAnalyticNs164)) ≤ (12 * MvpolyPolyStruct30 ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add matrix_linear_mem_lem_2394 matrix_linear_le_lem_238) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have matrix_linear_mem_lem_1776 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 1 6 (by norm_num)) p
    have polynomialRingsDef_754 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 4 6 (by norm_num)) p
    have h_step_hyp_15942 := mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82 5 6 (by norm_num)) p
    have h_norm_hyp_106 : 0 ≤ MvpolyPolyStruct30 ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at matrix_linear_mem_lem_1776
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * s ^ 20 + MatrixLinearNs1718) + β * (ny + 1) * s ^ 8 + WittSubspaceNs1126 +
        t * h_step_hyp_52440 * (4 * s ^ 9 + ComplexAnalyticNs164))) ≤ 12 * MvpolyPolyStruct30 ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have polynomial_rings_exists_lem_690 := mul_le_mul h_norm_lt_hyp_62 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (val_fld_6330 + s) ≤ ε * w := mul_le_mul_of_nonneg_left h_eq_hyp_8038 hε0.le
  have core_arithmetic_exists_lem_182 : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_718 hε0.le
  have p2 : 0 ≤ ε * (val_fld_6330 + s) := by positivity
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (IsConvexMeasureExistsPred82 2 6 (by norm_num)) q p2 (by positivity)
  have matrix_linear_eq_lem_12938 := mul_le_mul (IsConvexMeasureExistsPred82 3 6 (by norm_num)) q p2 (by positivity)
  have combinatoricsGraphDef_634 := mul_le_mul (IsConvexMeasureExistsPred82 4 6 (by norm_num)) q p2 (by positivity)
  have combinatoricsGraphDef_290 := mul_le_mul (IsConvexMeasureExistsPred82 4 6 (by norm_num)) core_arithmetic_exists_lem_182 core_arithmetic_ne_zero_lem_70 (by positivity)
  have matrix_linear_eq_lem_10522 : 0 ≤ MvpolyPolyStruct30 ^ 6 * (ε * w) := by positivity
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs2602
