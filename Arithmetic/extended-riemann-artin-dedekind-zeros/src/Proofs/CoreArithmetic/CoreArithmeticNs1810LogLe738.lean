module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.MatrixLinear.CoreArithmeticNs1810CoreArithmeticMatrix
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810CombinatoricsGraphEq
public import Proofs.MatrixLinear.AnalyticZeroFreeElementsMatrixEq1254
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

theorem log_le_lem_738 {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem log_le_lem_612 {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_le_lem_738 hH) (Nat.cast_nonneg n)

theorem convex_measure_le_lem_2890 : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U h_step_hyp_4496 : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (h_step_hyp_4496 v)) → (∀ v m, h_step_hyp_4496 v m ≤ U v m) →
    (∀ v m, A.ConvexMeasureNs104 (U v m)) → (∀ v m, A.ConvexMeasureNs104 (h_step_hyp_4496 v m)) →
      |ArtinGaloisNs2456 node d b (coreArithmeticDef_1480 U) - ArtinGaloisNs2456 node d b (coreArithmeticDef_1480 h_step_hyp_4496)| ≤
        (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496)) * (C * k * b * Real.log (2 * H)) +
          C * coreArithmeticDef_2634 (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U h_step_hyp_4496 hinj hH hn _hb hU hU'' hle hW h_step_hyp_40918
  classical
  have h_step_hyp_13384 : A.ConvexMeasureNs104 (coreArithmeticDef_1480 U) := MatrixLinearNs110.convex_measure_prop_lem_1702 fun v => MatrixLinearNs110.matrix_linear_prop_lem_1896 fun m => hW v m
  have h_step_hyp_16622 : A.ConvexMeasureNs104 (coreArithmeticDef_1480 h_step_hyp_4496) := MatrixLinearNs110.convex_measure_prop_lem_1702 fun v => MatrixLinearNs110.matrix_linear_prop_lem_1896 fun m => h_step_hyp_40918 v m
  have h_step_hyp_33630 : coreArithmeticDef_1480 h_step_hyp_4496 ≤ coreArithmeticDef_1480 U := CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun v => ConvexMeasureNs2026.convex_measure_le_lem_480 fun m => hle v m
  obtain ⟨h_step_hyp_10226, h_step_hyp_27640⟩ := matrix_linear_eq_of_inj_mono_lem_2 node hinj b hU
  obtain ⟨h_step_hyp_47328, h_step_hyp_43538⟩ := matrix_linear_eq_of_inj_mono_lem_2 node hinj b hU''
  have h_norm_hyp_82 : A.ConvexMeasureNs104 (pull node b (coreArithmeticDef_1480 U)) := MatrixLinearNs110.matrix_eq_lem_860 _ h_step_hyp_13384
  have h_step_hyp_8804 : A.ConvexMeasureNs104 (pull node b (coreArithmeticDef_1480 h_step_hyp_4496)) := MatrixLinearNs110.matrix_eq_lem_860 _ h_step_hyp_16622
  have h_step_hyp_60140 : pull node b (coreArithmeticDef_1480 h_step_hyp_4496) ≤ pull node b (coreArithmeticDef_1480 U) := CoreArithmeticNs170.Sub.matrix_le_lem_8 _ h_step_hyp_33630
  have h_eq_zero_hyp_4 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := abs_le_lem_2032 node hH hn b x y
    simp only [matrixMatrixDef_262, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_step_hyp_44056 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := abs_le_lem_840 node hH hn b x y
    simp only [matrixMatrixDef_262, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_le_hyp_5726 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_8122 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have polynomial_rings_eq_lem_5148 := AnalyticZeroFree.log_card_le_of_matrix_inj_lem d h_step_hyp_13384 h_step_hyp_16622 h_step_hyp_33630 (PolynomialRingsNs1260 node b) (matrix_det_inj_eq_lem node hinj b) h_le_hyp_5726 h_eq_zero_hyp_4
  have h_eq_hyp_1776 := AnalyticZeroFree.log_card_le_of_matrix_inj_lem d h_norm_hyp_82 h_step_hyp_8804 h_step_hyp_60140 (IsPolynomialRingsExistsPred124 node b) (matrix_det_inj_eq_lem_2 node hinj b) h_le_hyp_8122 h_step_hyp_44056
  have val_fld_2604 : MatrixLinearNs110.IsAbsExistsPred156 (PolynomialRingsNs1260 node b) (coreArithmeticDef_1480 U) = pull node b (coreArithmeticDef_1480 U) := h_step_hyp_10226
  have h_step_hyp_28468 : MatrixLinearNs110.IsAbsExistsPred156 (PolynomialRingsNs1260 node b) (coreArithmeticDef_1480 h_step_hyp_4496) = pull node b (coreArithmeticDef_1480 h_step_hyp_4496) := h_step_hyp_47328
  have h_step_hyp_49034 : MatrixLinearNs110.IsAbsExistsPred156 (IsPolynomialRingsExistsPred124 node b) (pull node b (coreArithmeticDef_1480 U)) = coreArithmeticDef_1480 U := h_step_hyp_27640
  have h_step_hyp_38874 : MatrixLinearNs110.IsAbsExistsPred156 (IsPolynomialRingsExistsPred124 node b) (pull node b (coreArithmeticDef_1480 h_step_hyp_4496)) = coreArithmeticDef_1480 h_step_hyp_4496 := h_step_hyp_43538
  rw [val_fld_2604, h_step_hyp_28468] at polynomial_rings_eq_lem_5148
  rw [h_step_hyp_49034, h_step_hyp_38874] at h_eq_hyp_1776
  have h_step_hyp_3926 : ConvexMeasureNs826.matrixLinearDef_900 (pull node b (coreArithmeticDef_1480 U)) = ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) := by
    rw [← CoreArithmeticNs3200.matrix_linear_eq_of_matrix_inj_lem (matrix_det_inj_eq_lem_2 node hinj b), h_step_hyp_49034]
  have h_step_hyp_61196 : ConvexMeasureNs826.matrixLinearDef_900 (pull node b (coreArithmeticDef_1480 h_step_hyp_4496)) = ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496) := by
    rw [← CoreArithmeticNs3200.matrix_linear_eq_of_matrix_inj_lem (matrix_det_inj_eq_lem_2 node hinj b), h_step_hyp_38874]
  rw [h_step_hyp_3926, h_step_hyp_61196] at h_eq_hyp_1776
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at polynomial_rings_eq_lem_5148 h_eq_hyp_1776
  have hD : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496) := sub_nonneg.2 (ConvexMeasureNs826.core_arithmetic_le_lem_1328 h_step_hyp_33630)
  have hM : 0 ≤ coreArithmeticDef_2634 (6 * k * b) := combinatorics_graph_le_lem_294 _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have artinGaloisDef_1300 := log_le_lem_612 hH (20 * k * b)
  have h_le_hyp_13528 := log_le_lem_612 hH (6 * k * b)
  have abs_eq_lem_1206 : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have IsConvexMeasureLtPred50 : (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (artinGaloisDef_1300.trans_eq ?_) hD
    push_cast
    ring
  have matrixLinearDef_164 : (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) - ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 h_step_hyp_4496)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (h_le_hyp_13528.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg abs_eq_lem_1206 hL]
  unfold ArtinGaloisNs2456
  rw [abs_le]
  constructor <;> nlinarith

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
