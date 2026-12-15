module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem integral_le_lem_138 {k : ℕ} (D : Data2 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : ℤ}
    (hst : s ≠ t) (hP : ((P : ℕ) : ℤ) ∣ s - t) (ht : D.MatrixLinearNs2764 ((t : ℚ), 1)) :
    dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((t : ℚ), 1)).matrix_linear_eq_lem_3254))
        ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_ne_zero_hyp_416 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have matrix_linear_eq_zero_lem_1390 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero h_ne_zero_hyp_416
  have ht' : ((t : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hs' : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hz : ConvexMeasureNs836 (convex_measure_eq_lem_3002 (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 ((t : ℚ), 1))) (R₀ + 1) := convex_measure_eq_lem_1544 (R₀ + 1) _
  have htc := integral_le_lem_50 P D.matrixLinearDef_38 hst hP hz
  rw [D.sum_eq_lem_2154 hs'] at htc
  have diff_det_eq_of_matrix_lem_6 : (convexMeasureDef_306 t).det ≠ 0 := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  have h_step_hyp_18170 : (-(convexMeasureDef_306 t) 0 1, (convexMeasureDef_306 t) 0 0) = ((t : ℚ), (1 : ℚ)) := by simp [convexMeasureDef_306]
  have hoff : D.MatrixLinearNs2764 (-(convexMeasureDef_306 t) 0 1, (convexMeasureDef_306 t) 0 0) := by rw [h_step_hyp_18170]; exact ht
  have hct := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass D hk (convexMeasureDef_306 t) diff_det_eq_of_matrix_lem_6 hoff (k : ℝ≥0) (by simp) h_ne_zero_hyp_416 _ (R₀ + 1) hz
  dsimp only at hct
  rw [h_step_hyp_18170, ← D.convex_measure_ne_zero_lem_170 ht] at hct
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem := core_arithmetic_le_lem_4534 D ht'
  have h_step_hyp_50286 := witt_subspace_eq_lem_2240 D hs' ht'
  have val_fld_5684 := D.convex_measure_eq_lem_882 ht'
  generalize D.matrixLinearDef_38.convex_measure_eq_lem_120 ((t : ℚ), 1) = AbelianHeightsNs252 at hz htc hct log_height_finrank_eq_zero_of_mvpoly_poly_lem h_step_hyp_50286 val_fld_5684 ⊢
  generalize D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) = CoreArithmeticNs1650 at htc h_step_hyp_50286 ⊢
  generalize h_step_hyp_5108 : convex_measure_eq_lem_3002 (R₀ + 1) ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252) = z at hz htc hct
  generalize h_step_hyp_26416 : (∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := A.pl P with core_arithmetic_eq_lem_15176
  have h_step_hyp_27618 : ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero]
  have h_ne_zero_hyp_458 : ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero]
  have hδ : dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) ≤ 1 := by
    rw [← core_arithmetic_le_lem_5052 matrix_linear_eq_zero_lem_1390 AbelianHeightsNs252, ← h_step_hyp_5108]
    exact (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans (core_arithmetic_le_lem_6688 (by omega) val_fld_5684 (sum_le_lem_672 D hR))
  have prop_fld_1244 : 0 ≤ dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := dist_nonneg
  have hr : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * k = norm_integral_eq_of_measurable_lem AbelianHeightsNs252.matrix_linear_eq_lem_3254 := by
    rw [convex_measure_eq_lem_6884]; push_cast; field_simp
  have hrs : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) = norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := by
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, h_step_hyp_50286]
  have hr0 : 0 ≤ norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := convex_measure_eq_zero_lem_728 _
  have hrR : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) ≤ R₀ := by
    have h2 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by exact_mod_cast sum_le_lem_672 D hR
    nlinarith
  generalize h_step_hyp_22344 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) = r at hr hrs hr0 hrR
  have artin_galois_eq_lem_6348 : (k : ℝ) * r ^ 2 - dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * ((k : ℝ) * r) - I ≤ v.b CoreArithmeticNs1650 (v.nu_2 z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) n = (k : ℝ)⁻¹ * v.b CoreArithmeticNs1650 n := by
    intro n
    rw [← core_arithmetic_le_lem_5052 matrix_linear_eq_zero_lem_1390 CoreArithmeticNs1650]
    show v.b (((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650).convex_measure_eq_lem_126 (-((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650).integrable_integral_eq_of_tendsto_lem)) n = _
    rw [v.convex_measure_eq_lem_1024]
    push_cast
    rfl
  have core_arithmetic_eq_of_matrix_lem_356 : r ^ 2 - dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) (v.nu_2 z) := by
    rw [hb]
    have : r ^ 2 - dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left artin_galois_eq_lem_6348 (inv_nonneg.2 h_lt_hyp_660.le)
  have h_step_hyp_30824 : v.convex_measure_eq_lem_7024 (v.nu_2 z) = 0 := (v.abs_eq_zero_lem_218 z z).2.1
  have hvt : v.convex_measure_eq_lem_7024 (v.nu_2 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254)) = 0 := (v.abs_eq_zero_lem_218 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) 0).2.1
  have hν : dist (v.nu_2 z) (v.nu_2 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254)) ≤ dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := by
    have := (v.abs_eq_zero_lem_218 z ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254)).1
    rwa [core_arithmetic_eq_zero_lem_808 h_step_hyp_27618] at this
  have h_le_hyp_918 : v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) (v.nu_2 z) - v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) (v.nu_2 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254)) ≤
      r * dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := by
    have h := abs_le_lem_266 v h_ne_zero_hyp_458 h_step_hyp_30824 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) (v.nu_2 z) - v.b ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) (v.nu_2 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254))| :=
          le_abs_self _
      _ ≤ r * dist (v.nu_2 z) (v.nu_2 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254)) := h
      _ ≤ r * dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) := mul_le_mul_of_nonneg_left hν hr0
  have h_deriv_dvd_hyp := (v.convex_measure_eq_zero_lem_526 ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254) ((k : ℝ≥0)⁻¹ • CoreArithmeticNs1650.matrix_linear_eq_lem_3254)).2 _ hvt
  rw [v.abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 h_step_hyp_27618, core_arithmetic_eq_zero_lem_808 h_ne_zero_hyp_458, hrs, h_step_hyp_22344] at h_deriv_dvd_hyp
  have hδr : dist z.matrix_linear_eq_lem_3254 ((k : ℝ≥0)⁻¹ • AbelianHeightsNs252.matrix_linear_eq_lem_3254) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [core_arithmetic_eq_of_matrix_lem_356, h_le_hyp_918, h_deriv_dvd_hyp, hδr]

end AnalyticZeroFree
