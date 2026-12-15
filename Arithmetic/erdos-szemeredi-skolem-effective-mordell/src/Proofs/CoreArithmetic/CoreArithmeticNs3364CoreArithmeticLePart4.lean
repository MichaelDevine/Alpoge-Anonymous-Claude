import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_le_lem_1580 (A : MatrixLinearNs110) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
  have hm := (A.pl q).convex_measure_eq_lem_1214
  have h₁ := FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)
  have h₂ : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ^ 2 ≤ 1 := (FilteredRingGrading.integral_eq_lem_300 T).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 h₂)

theorem core_arithmetic_eq_lem_6426 : IsCoreArithmeticEqPred1868 := by
  intro core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_3298 val_fld_6156
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx log_height_finrank_log_le_lem_8
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, core_arithmetic_eq_lem_9356, -⟩ := core_arithmetic_prop_lem_3032.MatrixLinearNs2798
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_6156 K hK
  obtain ⟨h_step_hyp_38392, IsPolyCoeffNatDegLePred6, h_eq_hyp_2968⟩ := val_fld_6156 a hK hS V x hx log_height_finrank_log_le_lem_8
  have h_step_hyp_22672 : K.CoreArithmeticNs2922 (((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.ind 1 _ 0 h_step_hyp_38392 IsPolyCoeffNatDegLePred6 hK.convex_measure_le_lem_3906 (witt_subspace_eq_of_mvpoly_poly_lem_350.mono 0 1 0 witt_subspace_eq_of_mvpoly_poly_lem_350.zero zero_le_one)).1
  have h_cont_hyp_126 := witt_subspace_eq_of_mvpoly_poly_lem_350.mv (a.mv z)⁻¹ _ h_step_hyp_22672.1
  have hmid := h_cont_hyp_126.2.2.2.2 h_step_hyp_22672
  have h_step_hyp_33602 : CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S a.F (((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    core_arithmetic_eq_lem_9356 K.S a.F _ _ _ _ _ _ _ (h_eq_hyp_2968 1) le_rfl (by linarith [hK.normDef_24.1])
      (mul_le_mul_of_nonneg_right (hK.core_arithmetic_le_lem_48 (by norm_num)) hK.core_arithmetic_le_lem_5734)
  have h_coeff_eq_hyp_48 := val_fld_3298 K.S a.F z (a.mv z) _ _ _ _ _ a.val_fld_160.1 (a.prop_fld_1470 z hz) h_step_hyp_33602
  have htop := a.top _ _ hmid (by positivity) h_coeff_eq_hyp_48
  have hvol : (A.pl a.q).convex_measure_eq_lem_7024 (a.mv z • a.Λ) = 0 := (A.witt_subspace_eq_lem_2598 a.q (a.mv z) a.Λ).1.trans a.convex_measure_eq_lem_7024
  have h₃ := (core_arithmetic_prop_lem_3032.exact.matrix_linear_le_lem_2088 A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (core_arithmetic_prop_lem_3032.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.coreArithmeticDef_44 z (x.eval V.val) =
      -logPrimeDef_12 d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) := by
    rw [← h₁]
    simp [CoreArithmeticLawsNs2.coreArithmeticDef_44]
  have hn : norm_integral_eq_of_measurable_lem ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 ≤ 1 := by
    rw [h_cont_hyp_126.2.1, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    simpa using core_arithmetic_le_lem_1580 A a.q (x.eval V.val)
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have e₁ : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 ≤
      K.coreArithmeticDef_1504 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.convex_measure_lt_lem_126 10).le matrix_eq_zero_lem_168.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.coreArithmeticDef_1504 4 * K.J := by
    have := hK.core_arithmetic_le_lem_4584 15
    have := hK.core_arithmetic_le_lem_4584 4
    simp only [CoreArithmeticNs104.coreArithmeticDef_1504, CoreArithmeticNs104.lam, Nat.cast_one]
    field_simp
  have e₃ : K.coreArithmeticDef_1504 10 + K.coreArithmeticDef_1504 4 + K.coreArithmeticDef_1504 40 ≤ K.coreArithmeticDef_1504 2 := by
    linarith [hK.convex_measure_le_lem_3740 (i := 3) (j := 10) (by norm_num), hK.convex_measure_le_lem_3740 (i := 3) (j := 4) (by norm_num),
      hK.convex_measure_le_lem_3740 (i := 3) (j := 40) (by norm_num), hK.core_arithmetic_le_lem_574 (i := 2) (j := 3) (by norm_num), hK.convex_measure_lt_lem_126 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ matrix_eq_zero_lem_168.le
  rw [hΨ]
  linarith
end Arithmetic2.E.CoreArithmeticNs3364
