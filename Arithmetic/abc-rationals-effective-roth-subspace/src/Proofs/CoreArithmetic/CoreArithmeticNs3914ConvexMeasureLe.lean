import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22 convexMeasureDef_462)
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

namespace CoreArithmeticNs2204

theorem convex_measure_le_lem_104 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem witt_subspace_le_lem_306 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ coreArithmeticDef_1102 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (convex_measure_le_lem_104 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ coreArithmeticDef_1102 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [coreArithmeticDef_1102, pow_succ, div_eq_mul_inv]
    gcongr
  have matrix_linear_eq_lem_9940 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have matrix_linear_eq_lem_662 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have matrix_linear_eq_lem_8308 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end CoreArithmeticNs2204

open CoreArithmeticNs2204 in
theorem core_arithmetic_eq_lem_23854 : CoreArithmeticNs2204 := by
  intro exp_eventually_lem_18 polynomial_rings_mem_of_has_deriv_deriv_lem schemes_curves_prop_lem_482 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW prop_fld_480 hj hQ diff_on_diff_exists_lem_8 he₁ he₂ h_le_hyp_11480 h_le_hyp_440
  obtain ⟨h, log_height_finrank_le_lem_62, good⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem U hA hW hj hQ diff_on_diff_exists_lem_8 he₁ he₂ h_le_hyp_11480 h_le_hyp_440
  obtain ⟨hT, matrix_linear_ne_zero_lem_686, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans hT
  have hl : coeff_abs_eq_zero_lem s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans matrix_linear_ne_zero_lem_686
  have val_fld_1682 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (IsConvexMeasureLePred s) s.lam := convex_measure_le_lem_104 (by linarith) (by linarith)
  have val_fld_6406 : (2 : ℝ) ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + sum_exists_lem_32 (coeff_abs_eq_zero_lem s) / 2)
  have h_le_hyp_4022 : (0 : ℝ) < lo (IsConvexMeasureLePred s) s.lam := by linarith
  have h_mem_hyp_3310 : 1 ≤ (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam := by nlinarith
  have coe : (((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, zmodDef_76, Real.coe_toNNReal _ h_le_hyp_4022.le]
  have coeff_ne_zero_of_val_lem : matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, zmodDef_76, Real.coe_toNNReal _ h_le_hyp_4022.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam)⁻¹ • h,
    (log_height_finrank_le_lem_62.smul hA (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_mem_hyp_3310)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := schemes_curves_prop_lem_482 (𝒮 p) (Q : ℤ) (exp_eventually_lem_18 hW p) (prop_fld_480 p) hj (U.deriv_norm_eventually_lem p)
    have val_fld_2864 : matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at val_fld_6406
      linarith
    set Z := IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2)) (fun v => tendstoCardNcardDef v • U.x p v) Q
    set b := (𝒮 p).T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) • poly_eq_lem_2 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).convexMeasureDef_4 b = (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam)⁻¹ • (𝒮 p).convexMeasureDef_4 ((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam) • b) := by
      rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, smul_smul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_smul]
    have d2 : dist ((𝒮 p).convexMeasureDef_4 Z) ((𝒮 p).convexMeasureDef_4 ((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam) • b)) ≤
        matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (3 * lo (IsConvexMeasureLePred s) s.lam * (coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s) + (coeff_abs_eq_zero_lem s)⁻¹ ^ 8)) := by
      rw [← e0, ConvexMeasureIncNs.prime_iff_lem_38]
      calc dist Z _ = dist (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) • (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s))⁻¹ • Z) (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) • poly_eq_lem_2 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ val_fld_2864, one_smul]
        _ = matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * dist ((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s))⁻¹ • Z) (poly_eq_lem_2 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := witt_subspace_le_lem_306 ht hl
    have h_le_hyp_15252 : IsConvexMeasureLePred s = (coeff_abs_eq_zero_lem s)⁻¹ ^ 2 := rfl
    rw [← h_le_hyp_15252] at key
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, e1, CoreArithmeticNs3666.convex_measure_eq_zero_lem, coe]
    have det_eq_lem_342 := dist_triangle (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 Z) ((𝒮 p).convexMeasureDef_4 ((matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * zmodDef_76 (IsConvexMeasureLePred s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h_step_hyp_27294 : 14 = lo (IsConvexMeasureLePred s) s.lam * (14 / lo (IsConvexMeasureLePred s) s.lam) := by field_simp
    have h_lt_hyp_1728 : (0 : ℝ) < matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) := by linarith
    have hsum : dist (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 Z) + matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (3 * lo (IsConvexMeasureLePred s) s.lam * (coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s) + (coeff_abs_eq_zero_lem s)⁻¹ ^ 8)) ≤
        (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂ + 7 / 2 * coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s)) := by
      have hp' : dist (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 Z) ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h_step_hyp_27294] at hp'
      have : (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam * (14 / lo (IsConvexMeasureLePred s) s.lam + 3 * (coeff_abs_eq_zero_lem s)⁻¹ ^ 8) ≤
          (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam * (coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s) / 2) := by gcongr
      nlinarith
    linarith

end Arithmetic2.E.CoreArithmeticNs3914
