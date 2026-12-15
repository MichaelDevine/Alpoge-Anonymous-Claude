module

public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1072CombinatoricsGraphInj
import Proofs.CoreArithmetic.CoreArithmeticNs1810LogSumLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.MatrixLinearNs680

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem sum_le_lem_238 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := by
  let D' : ConvexMeasureNs2026.Data2 A.M k :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_iff_lem_104 }
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = 0 := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D']
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ 0 := by
    have h := WittSubspaceNs838.matrix_linear_le_lem_668 (D'.convex_measure_eq_lem_882 hp)
    rwa [h_eq_hyp_1778, Nat.cast_zero] at h
  have h_eq_hyp_8354 : (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [D'.sum_eq_lem_2154 hp]
    simp [D', FilteredRingGrading.convex_measure_eq_zero_lem_854]
  have hsq := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) = 0 := by
    have hc0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = 0 := le_antisymm h_mem_hyp_3636 (convex_measure_eq_zero_lem_728 _)
    rw [hc0, h_eq_hyp_8354] at hsq
    have h2 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := ConvexMeasureNs2026.sum_le_lem_754 D D' rfl p hp
  calc norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) + norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := rfl

private theorem matrix_linear_eq_lem_2092 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

private theorem matrix_linear_le_lem_1604 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem matrix_linear_prop_lem_2504 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u : w.A.M.F} {R R' : ℝ} (hu : ConvexMeasureExactNs u R) (h : R ≤ R') :
    ConvexMeasureExactNs u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem matrix_linear_le_lem_622 (v : Node2) : (3 : ℝ) ≤ mvpolyPolyDef_574 v ∧ (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mvpolyPolyDef_574]

private theorem log_le_lem_148 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem witt_subspace_le_lem_792 {C₀ ϖ IsCoreArithmeticEqPred2394 ArtinGaloisNs2390 M L CoreArithmeticNs286 PolynomialRingsNs1028 h_sum_hyp_298 matrix_norm_abs_exists_lem : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (h_le_hyp_12578 : 0 ≤ matrix_norm_abs_exists_lem) (h_step_hyp_21180 : CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) = L * ϖ) (h_sum_hyp_326 : h_sum_hyp_298 ≤ ϖ * IsCoreArithmeticEqPred2394 + 3 * ϖ * ArtinGaloisNs2390)
    (h_step_hyp_25618 : matrix_norm_abs_exists_lem ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : PolynomialRingsNs1028 ≤ h_sum_hyp_298 + C₀ * 3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem + C₀ * 3 * CoreArithmeticNs286 * Real.log (2 * 3 * CoreArithmeticNs286)) :
    PolynomialRingsNs1028 / (3 * ϖ) ≤ IsCoreArithmeticEqPred2394 / 3 + ArtinGaloisNs2390 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have h_ne_zero_hyp_1776 : 0 < ϖ := by linarith
  have val_fld_5594 : 0 ≤ |C₀| := abs_nonneg C₀
  have h_log_le_hyp_508 : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have h_log_le_hyp_158 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have val_fld_5822 : C₀ * 3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem) ≤ |C₀| * (3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * matrix_norm_abs_exists_lem ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul h_log_le_hyp_508 h_step_hyp_25618 h_le_hyp_12578 (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * matrix_norm_abs_exists_lem) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 val_fld_5594
    linarith
  have h_log_hyp_62 : Real.log (2 * 3 * CoreArithmeticNs286) = Real.log (6 * CoreArithmeticNs286) := by norm_num
  have val_fld_6406 : C₀ * 3 * CoreArithmeticNs286 * Real.log (2 * 3 * CoreArithmeticNs286) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [h_log_hyp_62, mul_assoc, h_step_hyp_21180]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem abs_le_lem_1756 {C₀ ϖ h_step_hyp_63106 coreArithmeticDef_1360 δ IsCoreArithmeticEqPred2394 ArtinGaloisNs2390 M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (h_step_hyp_49348 : 0 ≤ coreArithmeticDef_1360) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ IsCoreArithmeticEqPred2394) (h_norm_le_hyp_38 : 0 ≤ ArtinGaloisNs2390) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (h_step_hyp_3686 : Dc ≤ IsCoreArithmeticEqPred2394 / 3 + ArtinGaloisNs2390 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (h_step_hyp_63106 + (4 * coreArithmeticDef_1360 + δ) + 5 / ϖ) + δ ≤ 3 * h_step_hyp_63106 + (700 * |C₀| + 100) * (coreArithmeticDef_1360 + δ + 1 / ϖ) ∧
    3 * Dc + ArtinGaloisNs2390 ≤ IsCoreArithmeticEqPred2394 + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + ArtinGaloisNs2390) ∧
    3 * ((4 * coreArithmeticDef_1360 + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (coreArithmeticDef_1360 + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (IsCoreArithmeticEqPred2394 + ϖ * M ^ 2 + L + ArtinGaloisNs2390) := by
  have val_fld_5594 : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have h_step_hyp_48100 : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (coreArithmeticDef_1360 + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg val_fld_5594 hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg val_fld_5594 hL
  have h_le_hyp_6776 : 0 ≤ |C₀| * ArtinGaloisNs2390 := mul_nonneg val_fld_5594 h_norm_le_hyp_38
  have prop_fld_1748 : 0 ≤ |C₀| * IsCoreArithmeticEqPred2394 := mul_nonneg val_fld_5594 hsC
  rw [h5, h_step_hyp_48100]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem log_sum_le_lem_38 : ∃ C₀ : ℝ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (hasDerivDef_8 : Fin 3 → w.A.M.F) (CoreArithmeticNs286 : ℕ)
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) CoreArithmeticNs286), (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) → 1 ≤ CoreArithmeticNs286 →
    w.d.D ((PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 CoreArithmeticNs286 hz).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (hasDerivDef_8 v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 +
        C₀ * 3 * CoreArithmeticNs286 * Real.log (2 * 3 * CoreArithmeticNs286) := by
  obtain ⟨C₀, hC₀⟩ := ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.log_inj_abs_le_lem_4
  refine ⟨C₀, fun w hasDerivDef_8 CoreArithmeticNs286 hz hfin h_le_hyp_8984 => ?_⟩
  have h_ne_zero_hyp_186 : ∀ v : Fin 3, (PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 CoreArithmeticNs286 hz).g v =
      matrixMatrixDef_262 ℚ (ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have matrix_linear_le_lem_796 : ∀ v : Fin 3, (ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306, Matrix.det_fin_two]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v : Fin 3, matrixMatrixDef_2 (ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306]
  let E : MatrixLinearNs110.WittSubspaceNs624 w.A 3 := MatrixLinearNs110.WittSubspaceNs624.mk (PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 CoreArithmeticNs286 hz)
    (fun v => ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306 ((![0, 1, 2] : Fin 3 → ℤ) v)) h_ne_zero_hyp_186 matrix_linear_le_lem_796 hfin 2 supp_coeff_le_of_mvpoly_poly_lem_80
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 CoreArithmeticNs286 (by norm_num) inj_eq_lem_582 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) h_le_hyp_8984
  have hoff : (PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 CoreArithmeticNs286 hz).MatrixLinearNs2764 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_ne_zero_hyp_186]
    fin_cases v <;> simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306]
  have h_step_hyp_39576 : (PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 CoreArithmeticNs286 hz).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.convex_measure_eq_lem_120 (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hoff
  rw [h_step_hyp_39576]
  push_cast at hsone
  exact hsone

private theorem matrix_linear_le_lem_772 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (CoreArithmeticNs286 : ℕ)
    (y : Fin 3 → ConvexMeasureNs1988 w Γ) (X₀ : towerBound → Γ) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, WittSubspaceNs42 (y v) R (D v) o) (hR : R ≤ CoreArithmeticNs286 / ϖ) (hb : ∀ v, norm_integral_eq_of_measurable_lem ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ CoreArithmeticNs286 y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have h_step_hyp_49914 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_lt_hyp_78 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_hyp_1776
  show norm_integral_eq_of_measurable_lem ((3 : ℝ≥0) • PolynomialRingsNs52.injDef_54 inj_eq_lem_582 (1, 0) ϖ CoreArithmeticNs286 y X₀) ≤ _
  unfold PolynomialRingsNs52.injDef_54
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have h_mem_hyp_3636 := FilteredRingGrading.convex_measure_eq_lem_4926 hm ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have h_step_hyp_46964 : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).matrix_linear_eq_lem_3254 ≤
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).integrable_integral_eq_of_tendsto_lem]
  have hG := sum_le_lem_238 (PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀) hp
  have val_fld_5684 : ∀ v, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show norm_integral_eq_of_measurable_lem (ConvexMeasureNs2026.convex_measure_eq_lem_3002 CoreArithmeticNs286 ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ h_step_hyp_40824
    have hd := matrix_linear_le_lem_1604 h_lt_hyp_78 (matrix_linear_prop_lem_2504 hu.range hR) hud
    have h1 := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 CoreArithmeticNs286 ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (val_fld_5684 0) (val_fld_5684 1)) (val_fld_5684 2)
  have key : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).matrix_linear_eq_lem_3254 ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ h_ne_zero_hyp_1776]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), (0 : ℚ))).matrix_linear_eq_lem_3254) * ϖ =
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.injDef_34 inj_eq_lem_582 ϖ CoreArithmeticNs286 y X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), (0 : ℚ))).matrix_linear_eq_lem_3254 := by
    field_simp
  rw [e]
  exact key

private theorem abs_le_lem_1904 {C₀ ϖ ν coreArithmeticDef_1360 δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (h_step_hyp_49348 : 0 ≤ coreArithmeticDef_1360)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * coreArithmeticDef_1360 + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + coreArithmeticDef_1360 + 1) := by
  have h_ne_zero_hyp_1776 : 0 < ϖ := by linarith
  have val_fld_5594 : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ h_ne_zero_hyp_1776]
  have h1 : 0 ≤ |C₀| * (ν + coreArithmeticDef_1360 + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg h_ne_zero_hyp_1776.le hν, mul_nonneg h_ne_zero_hyp_1776.le h_step_hyp_49348]

theorem matrix_linear_le_lem_2078 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, ConvexMeasureStruct30 S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (CoreArithmeticNs286 : ℕ) (z : Node2 → ConvexMeasureNs1988 w Γ) (CombinatoricsGraphNs140 : Node2 → ℝ) {ArtinGaloisNs912 coreArithmeticDef_1360 ν : ℝ},
    0 ≤ ArtinGaloisNs912 → 0 ≤ coreArithmeticDef_1360 → 0 ≤ ν → (∀ i, 0 ≤ CombinatoricsGraphNs140 (injAbsDef_2 i)) →
    (∀ i, WittSubspaceNs42 (z (injAbsDef_2 i)) ArtinGaloisNs912 (CombinatoricsGraphNs140 (injAbsDef_2 i)) coreArithmeticDef_1360) → (∀ i, coreArithmeticDef_414 (z (injAbsDef_2 i)) ≤ ν) →
    (ϖ : ℝ) * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 2) + 4 ≤ CoreArithmeticNs286 → (CoreArithmeticNs286 : ℝ) / ϖ + 4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 10 ≤ S₁ →
    C * (∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) + ϖ * (ν + coreArithmeticDef_1360 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    WittSubspaceNs42 (convexMeasureDef_876 ϖ CoreArithmeticNs286 z) (3 * (CoreArithmeticNs286 / ϖ) + C * (coreArithmeticDef_1360 + δ + 1 / ϖ))
            (∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) +
              C * (ϖ * (ν + coreArithmeticDef_1360 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (coreArithmeticDef_1360 + δ + 1 / ϖ)) ∧
      coreArithmeticDef_414 (convexMeasureDef_876 ϖ CoreArithmeticNs286 z) ≤ C * (ν + coreArithmeticDef_1360 + 1) := by
  obtain ⟨C₀, hC₀⟩ := log_sum_le_lem_38
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ CoreArithmeticNs286 z CombinatoricsGraphNs140 ArtinGaloisNs912 coreArithmeticDef_1360 ν h_norm_le_hyp_36 h_step_hyp_49348 hν hDz hzr h_mem_hyp_3560 h_le_hyp_12520 hS₁ hS
  have val_fld_5594 : 0 ≤ |C₀| := abs_nonneg C₀
  have h_step_hyp_49914 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_le_hyp_4056 : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hr.prop_fld_1016
  have hδ1 : δ ≤ 1 := hr.prop_fld_2226
  have prop_fld_1244 : 0 ≤ δ := le_trans (by positivity) hr.prop_fld_1112
  have h_le_hyp_3930 : (4 : ℝ) ≤ CoreArithmeticNs286 := by nlinarith
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_norm_le_hyp_38 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_hyp_372
  have h_step_hyp_37910 : 0 ≤ Real.log (6 * CoreArithmeticNs286) := Real.log_nonneg (by linarith)
  have h_step_hyp_46352 : 0 ≤ (CoreArithmeticNs286 : ℝ) * Real.log (6 * CoreArithmeticNs286) / ϖ := by positivity
  have prop_fld_1538 : 0 ≤ (ϖ : ℝ) * (ν + coreArithmeticDef_1360 + 1) ^ 2 := by positivity
  have h_step_hyp_22396 := fun i : Fin 3 => matrix_linear_le_lem_622 (injAbsDef_2 i)
  have h_step_hyp_1454 : 0 ≤ ∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(h_step_hyp_22396 i).1]) (hDz i)
  have h_ne_zero_hyp_906 : 0 ≤ ∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) + ϖ * (ν + coreArithmeticDef_1360 + 1) ^ 2 +
      CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have h_eq_hyp_6070 : ∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) + ϖ * (ν + coreArithmeticDef_1360 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left h_ne_zero_hyp_906 (by linarith)) hS
  have h_le_hyp_6686 : ArtinGaloisNs912 ≤ S₁ := by
    have : 0 ≤ (CoreArithmeticNs286 : ℝ) / ϖ := by positivity
    linarith
  have h_step_hyp_51098 : ∀ i, CombinatoricsGraphNs140 (injAbsDef_2 i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : CombinatoricsGraphNs140 (injAbsDef_2 i) ≤ (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(h_step_hyp_22396 i).1])
    have h2 : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) ≤ ∑ j, (mvpolyPolyDef_574 (injAbsDef_2 j) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 j) :=
      Finset.single_le_sum (f := fun j => (mvpolyPolyDef_574 (injAbsDef_2 j) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 j))
        (fun j _ => mul_nonneg (by linarith [(h_step_hyp_22396 j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → ConvexMeasureNs1988 w Γ := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i))
  have hyR : ∀ i, WittSubspaceNs42 (y i) (4 * ArtinGaloisNs912 + δ) ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) + S₁ ^ 6 * Real.log S)
      (4 * coreArithmeticDef_1360 + δ) := by
    intro i
    have h := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 hr (mvpolyPolyDef_574 (injAbsDef_2 i)) (by linarith [(h_step_hyp_22396 i).2]) h_le_hyp_6686 (h_step_hyp_51098 i) (hzr i)
    have hR' : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * ArtinGaloisNs912 ≤ 4 * ArtinGaloisNs912 := mul_le_mul_of_nonneg_right (h_step_hyp_22396 i).2 h_norm_le_hyp_36
    have ho' : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * coreArithmeticDef_1360 ≤ 4 * coreArithmeticDef_1360 := mul_le_mul_of_nonneg_right (h_step_hyp_22396 i).2 h_step_hyp_49348
    exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 h (by linarith) le_rfl (by linarith)
  have h_le_hyp_13452 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 h_ne_zero_hyp_1776.le
  have h_mem_hyp_2632 : (ϖ : ℝ) * ((4 * ArtinGaloisNs912 + δ) + (4 * coreArithmeticDef_1360 + δ)) + 4 ≤ CoreArithmeticNs286 := by linarith
  have h_step_hyp_53540 : 4 * ArtinGaloisNs912 + δ ≤ CoreArithmeticNs286 / ϖ := by
    rw [le_div_iff₀ h_ne_zero_hyp_1776]
    have : (4 * ArtinGaloisNs912 + δ) * ϖ ≤ (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1776.le
    linarith
  rcases em (∃ X₀ : towerBound → Γ, MatrixLinearNs1134 X₀) with ⟨X₀, h_step_hyp_40824⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : coreArithmeticDef_414 (convexMeasureDef_876 ϖ CoreArithmeticNs286 z) = 0 := by simp [PolynomialRingsNs52.coreArithmeticDef_414, hno]
    rw [h0]
    positivity
  obtain ⟨hasDerivDef_8, hz, hfin, h_step_hyp_20480, hdist, h_mem_hyp_2010⟩ := CombinatoricsGraphNs1072.combinatorics_graph_prop_of_inj_lem_2 (k := 3) (by norm_num) inj_eq_lem_582 hϖ
    (R₀ := CoreArithmeticNs286) (z := y) (fun i => (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) + S₁ ^ 6 * Real.log S) hyR h_mem_hyp_2632 X₀ h_step_hyp_40824
  have hc := h_mem_hyp_2010 (1, 0) log_le_lem_148
  simp only [Nat.cast_ofNat] at hc
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ v, norm_integral_eq_of_measurable_lem ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : norm_integral_eq_of_measurable_lem ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (mvpolyPolyDef_574 (injAbsDef_2 v) * norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀)) := by
      show norm_integral_eq_of_measurable_lem (ϖ • (mvpolyPolyDef_574 (injAbsDef_2 v) • (z (injAbsDef_2 v)).Y X₀)) = _
      rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
    have h3 : norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀) ≤ ν := by rw [← PolynomialRingsNs52.matrix_linear_exists_lem_1344 _ X₀ h_step_hyp_40824]; exact h_mem_hyp_3560 v
    have h5 : (mvpolyPolyDef_574 (injAbsDef_2 v) : ℝ) * norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀) ≤ 4 * ν :=
      calc (mvpolyPolyDef_574 (injAbsDef_2 v) : ℝ) * norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀) ≤ 4 * norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (h_step_hyp_22396 v).2 (convex_measure_eq_zero_lem_728 _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (mvpolyPolyDef_574 (injAbsDef_2 v) * norm_integral_eq_of_measurable_lem ((z (injAbsDef_2 v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 h_ne_zero_hyp_1776.le
      _ = 4 * ϖ * ν := by ring
  have h_le_hyp_7674 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg h_ne_zero_hyp_1776.le hν
  have h_le_hyp_5734 : 0 ≤ (ϖ : ℝ) * coreArithmeticDef_1360 := mul_nonneg h_ne_zero_hyp_1776.le h_step_hyp_49348
  have h_step_hyp_892 : ∀ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ≤ 5 * ϖ * (ν + coreArithmeticDef_1360 + 1) := by
    intro v
    have h1 := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 (hasDerivDef_8 v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have core_arithmetic_eq_lem_23628 := polynomial_rings_eq_of_mvpoly_poly_lem_560 v
    linarith
  have h_le_hyp_8984 : 1 ≤ CoreArithmeticNs286 := by exact_mod_cast (show (1 : ℝ) ≤ CoreArithmeticNs286 by linarith)
  have hF := hC₀ w hasDerivDef_8 CoreArithmeticNs286 hz hfin h_le_hyp_8984
  have h_sum_hyp_326 : ∑ v, w.d.D (hasDerivDef_8 v) ≤ ϖ * ∑ i, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (hasDerivDef_8 v) ≤ ∑ v, (ϖ : ℝ) * ((mvpolyPolyDef_574 (injAbsDef_2 v) : ℝ) * CombinatoricsGraphNs140 (injAbsDef_2 v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => h_step_hyp_20480 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have h_step_hyp_25618 : ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + coreArithmeticDef_1360 + 1) ^ 2 := by
    calc ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + coreArithmeticDef_1360 + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h_step_hyp_892 v) 2
      _ = _ := by simp; ring
  have h_sum_le_hyp_32 : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_hyp_21180 : (CoreArithmeticNs286 : ℝ) * Real.log (6 * CoreArithmeticNs286) = (CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ) * ϖ := by
    field_simp
  have h_eq_hyp_8588 := witt_subspace_le_lem_792 h_step_hyp_49914 h_step_hyp_46352 h_sum_le_hyp_32 h_step_hyp_21180 h_sum_hyp_326 h_step_hyp_25618 hF
  obtain ⟨hA1, hA2, val_fld_2980, val_fld_5760⟩ := abs_le_lem_1756 (h_step_hyp_63106 := CoreArithmeticNs286 / ϖ) h_step_hyp_49914 h_step_hyp_49348 prop_fld_1244 h_step_hyp_1454 h_norm_le_hyp_38 h_step_hyp_46352 prop_fld_1538 h_eq_hyp_8588
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ h_ne_zero_hyp_1776]
    linarith
  have hcR : (CoreArithmeticNs286 : ℝ) / ϖ + (4 * coreArithmeticDef_1360 + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨PolynomialRingsNs52.witt_subspace_prop_lem_1006 h3 hA1 hA2 val_fld_2980, ?_⟩
  rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 _ X₀ h_step_hyp_40824]
  exact le_trans (matrix_linear_le_lem_772 ϖ hϖ CoreArithmeticNs286 y X₀ h_step_hyp_40824 _ hyR h_step_hyp_53540 polynomial_rings_eq_of_mvpoly_poly_lem_560) (abs_le_lem_1904 h_step_hyp_49914 hν h_step_hyp_49348 hδ1)

end ArtinDedekindLSeries.CoreArithmeticNs130.MatrixLinearNs680
