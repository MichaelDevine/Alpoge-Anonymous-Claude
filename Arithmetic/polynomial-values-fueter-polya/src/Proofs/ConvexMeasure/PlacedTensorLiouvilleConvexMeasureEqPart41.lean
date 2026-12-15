module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEq522
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart10

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1422
variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F)
theorem convex_measure_eq_zero_lem_108 : convex_measure_le_lem_46 s z (IsAbelianHeightsLePred24 Λ z') = tensorLiouvilleDef_126 z z' := by
  rw [convex_measure_le_lem_46, IsAbelianHeightsLePred24, FilteredRingGrading.convex_measure_eq_lem_6452, convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_lt_lem_368]
  exact congrArg (FilteredRingGrading.integralDef_30 · z') (funext fun S => ConvexMeasureNs1758.convex_measure_eq_zero_lem_108 s z S)
theorem convex_measure_eq_zero_lem_968 : convex_measure_le_lem_46 s (0 : M.F) ξ = 0 := ConvexMeasureNs166.convex_measure_eq_zero_lem_968 ξ s
theorem convex_measure_eq_zero_lem_1122 : convex_measure_le_lem_46 s z (0 : ConvexMeasureNs1422 Λ M) = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_100 (ConvexMeasureNs166.convex_measure_eq_zero_lem_316 s z)
theorem convex_measure_lt_lem_58 (a : ℝ≥0) : convex_measure_le_lem_46 s z (a • ξ) = a * convex_measure_le_lem_46 s z ξ := ConvexMeasureNs166.convex_measure_lt_lem_58 s z a ξ
theorem sum_eq_lem_966 (a : ℝ≥0) : PolynomialRingsNs64 (a • ξ) = a * ξ.PolynomialRingsNs64 :=
  FilteredRingGrading.integral_eq_lem_356 (ConvexMeasureNs1758.convex_measure_eq_lem_7616 (Λ := Λ) (M := M) ▸ ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 ⊥) (ConvexMeasureNs1758.convex_measure_eq_lem_700 (Λ := Λ) (M := M) ▸ ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 ⊤) a ξ
theorem convex_measure_le_lem_782 : convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z η ≤ norm_integral_eq_of_measurable_lem z * dist ξ η := ConvexMeasureNs166.convex_measure_le_lem_782 ξ η s z
theorem matrix_linear_le_of_tendsto_lem_6 : convex_measure_le_lem_46 s z ξ + tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z') ξ ≤ convex_measure_le_lem_46 s (z ⊞₂ z') ξ :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := fun ξ => convex_measure_le_lem_46 s z ξ + tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z') ξ) (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) (by fun_prop)
    (fun f c => ConvexMeasureNs166.abs_le_lem_2318 c f s z z') ξ
theorem convex_measure_le_lem_3826 : convex_measure_le_lem_46 s z ξ ≤ tensorLiouvilleDef_126 z (ξ.convex_measure_eq_lem_120 s) :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (by fun_prop) (cont_eq_lem_206.comp (continuous_const.prodMk (ConvexMeasureNs166.convex_measure_eq_of_cont_lem_56 s)))
    (fun f c => ConvexMeasureNs166.convex_measure_le_lem_3824 c f s z) ξ
theorem matrix_linear_le_lem_486 : (convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ) - (convex_measure_le_lem_46 s z η - convex_measure_le_lem_46 s z' η) ≤ dist z z' * dist ξ η :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem_4 (F := fun ξ η => (convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ) - (convex_measure_le_lem_46 s z η - convex_measure_le_lem_46 s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => ConvexMeasureNs166.convex_measure_le_lem_2564 c c' f s z z') ξ η
theorem matrix_linear_le_lem_2242 : convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ ≤ dist z z' * norm_integral_eq_of_measurable_lem ξ := by
  simpa only [convex_measure_eq_zero_lem_1122, sub_zero, norm_integral_eq_of_measurable_lem] using matrix_linear_le_lem_486 ξ 0 s z z'
theorem matrix_linear_eq_lem_7412 : IsConvexMeasureLePred68 fun z => convex_measure_le_lem_46 s z ξ := fun z z' t ht =>
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := fun ξ => (1 - t) * convex_measure_le_lem_46 s z ξ + t * convex_measure_le_lem_46 s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => ConvexMeasureNs166.convex_measure_eq_lem_1896 c f s z z' t ht) ξ
theorem convex_measure_le_lem_2010 : tensorLiouvilleDef_126 ξ η - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * (convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ)) * norm_integral_eq_of_measurable_lem η ≤
    convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem_4
    (F := fun ξ η => tensorLiouvilleDef_126 ξ η - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * (convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ)) * norm_integral_eq_of_measurable_lem η)
    (G := fun _ η => convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η) (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) (by fun_prop)
    (fun f c c' => ConvexMeasureNs166.convex_measure_le_lem_2648 c c' f s z z') ξ η
theorem matrix_linear_le_lem_1874 (h : dist z z' * norm_integral_eq_of_measurable_lem ξ ≤ convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ) :
    dist z z' * tensorLiouvilleDef_126 ξ η ≤ norm_integral_eq_of_measurable_lem ξ * (convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η) := by
  rcases (convex_measure_eq_zero_lem_728 ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, convex_measure_iff_lem_82.1 h₀.symm, convex_measure_eq_zero_lem_578, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * norm_integral_eq_of_measurable_lem ξ :=
    ⟨⟨dist z z' / norm_integral_eq_of_measurable_lem ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := convex_measure_le_lem_2010 (a • ξ) η s z z'
  rw [convex_measure_lt_lem_58, convex_measure_lt_lem_58, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
theorem matrix_eq_lem_2718 : (ξ.hom φ hφ).convex_measure_eq_lem_120 s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (ξ.convex_measure_eq_lem_120 s) := rfl
theorem convex_measure_eq_lem_1708 : convex_measure_le_lem_46 s (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) (ξ.hom φ hφ) = convex_measure_le_lem_46 s z ξ := by
  rw [convex_measure_le_lem_46, hom, FilteredRingGrading.convex_measure_eq_lem_6452, funext (ConvexMeasureNs1758.convex_measure_eq_lem_1708 φ hφ s z), convex_measure_le_lem_46]
end
theorem convex_measure_eq_lem_1338 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (γ • s) := rfl
theorem convex_measure_eq_lem_6728 [DecidableEq K] (γ : GL (Fin 2) K) : tensorLiouvilleDef_126 (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) (η.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = tensorLiouvilleDef_126 ξ η ∧ (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).PolynomialRingsNs64 = ξ.PolynomialRingsNs64 ∧
    convex_measure_le_lem_46 s z (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = convex_measure_le_lem_46 (γ • s) z ξ :=
  ⟨FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).map_inf ξ η, lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_le_lem_2198 γ (ξ.step a),
    (FilteredRingGrading.convex_measure_eq_lem_6452 ..).trans (congrArg (FilteredRingGrading.integralDef_30 · ξ) (funext (ConvexMeasureNs1758.convex_measure_eq_lem_2664 γ s z)))⟩
theorem convex_measure_eq_lem_5028 : ξ.convexMeasureDef_12.convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (Λ.up 1 s) := rfl
theorem convex_measure_eq_lem_4434 : tensorLiouvilleDef_126 ξ.convexMeasureDef_12 η.convexMeasureDef_12 = tensorLiouvilleDef_126 ξ η ∧ ξ.convexMeasureDef_12.PolynomialRingsNs64 = Λ.q * ξ.PolynomialRingsNs64 ∧
    convex_measure_le_lem_46 s ((Λ.q : ℝ≥0) • z) ξ.convexMeasureDef_12 = Λ.q * convex_measure_le_lem_46 (Λ.up 1 s) z ξ :=
  ⟨FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (ConvexMeasureNs1758.convexMeasureDef_12 (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_eq_lem_5776 (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (FilteredRingGrading.convex_measure_eq_lem_6452 ..).trans ((congrArg (FilteredRingGrading.integralDef_30 · ξ) (funext (ConvexMeasureNs1758.convex_measure_eq_lem_762 s z))).trans
      (FilteredRingGrading.measurable_integral_iff_lem ..))⟩
theorem convex_measure_le_lem_1676 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) :
    tensorLiouvilleDef_126 ξ η ≤ tensorLiouvilleDef_126 (ξ.core_arithmetic_le_of_poly_lem_2 d) (η.core_arithmetic_le_of_poly_lem_2 d) ∧ norm_integral_eq_of_measurable_lem (ξ.core_arithmetic_le_of_poly_lem_2 d) = norm_integral_eq_of_measurable_lem ξ := FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ η
end ConvexMeasureNs1422
end ConvexMeasureNs2026
end PlacedTensorLiouville
