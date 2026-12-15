module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart42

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
  FilteredRingGrading.integral_eq_lem_356 (by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616]; exact ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 _)
    (by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700]; exact ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 _) a ξ
theorem convex_measure_le_lem_782 : convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z η ≤ norm_integral_eq_of_measurable_lem z * dist ξ η := ConvexMeasureNs166.convex_measure_le_lem_782 ξ η s z
theorem matrix_linear_le_of_tendsto_lem_6 : convex_measure_le_lem_46 s z ξ + tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z') ξ ≤ convex_measure_le_lem_46 s (z ⊞₂ z') ξ :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := fun ξ => convex_measure_le_lem_46 s z ξ + tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z') ξ) (G := convex_measure_le_lem_46 s (z ⊞₂ z'))
    (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) (by fun_prop) (fun f c => ConvexMeasureNs166.abs_le_lem_2318 c f s z z') ξ
theorem convex_measure_le_lem_3826 : convex_measure_le_lem_46 s z ξ ≤ tensorLiouvilleDef_126 z (ξ.convex_measure_eq_lem_120 s) :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := convex_measure_le_lem_46 s z) (G := fun ξ => tensorLiouvilleDef_126 z (ξ.convex_measure_eq_lem_120 s)) (by fun_prop)
    (cont_eq_lem_206.comp (continuous_const.prodMk (ConvexMeasureNs166.convex_measure_eq_of_cont_lem_56 s)))
    (fun f c => ConvexMeasureNs166.convex_measure_le_lem_3824 c f s z) ξ
theorem matrix_linear_le_lem_486 : (convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ) - (convex_measure_le_lem_46 s z η - convex_measure_le_lem_46 s z' η) ≤ dist z z' * dist ξ η :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem_4 (F := fun ξ η => (convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ) - (convex_measure_le_lem_46 s z η - convex_measure_le_lem_46 s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => ConvexMeasureNs166.convex_measure_le_lem_2564 c c' f s z z') ξ η
theorem matrix_linear_le_lem_2242 : convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ ≤ dist z z' * norm_integral_eq_of_measurable_lem ξ :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := fun ξ => convex_measure_le_lem_46 s z ξ - convex_measure_le_lem_46 s z' ξ) (G := fun ξ => dist z z' * norm_integral_eq_of_measurable_lem ξ)
    (by fun_prop) (by unfold norm_integral_eq_of_measurable_lem; fun_prop) (fun f c => ConvexMeasureNs166.convex_measure_le_lem_3944 c f s z z') ξ
theorem matrix_linear_eq_lem_7412 : IsConvexMeasureLePred68 fun z => convex_measure_le_lem_46 s z ξ := by
  intro x y t ht
  exact ConvexMeasureNs166.convex_measure_le_of_cont_lem (F := fun ξ => (1 - t) * convex_measure_le_lem_46 s x ξ + t * convex_measure_le_lem_46 s y ξ) (G := convex_measure_le_lem_46 s (polynomial_rings_eq_lem_2166 x y t))
    (by fun_prop) (by fun_prop) (fun f c => ConvexMeasureNs166.convex_measure_eq_lem_1896 c f s x y t ht) ξ
theorem convex_measure_le_lem_2010 : tensorLiouvilleDef_126 ξ η - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * (convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ)) * norm_integral_eq_of_measurable_lem η ≤
    convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η :=
  ConvexMeasureNs166.convex_measure_le_of_cont_lem_4
    (F := fun ξ η => tensorLiouvilleDef_126 ξ η - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * (convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ)) * norm_integral_eq_of_measurable_lem η)
    (G := fun _ η => convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η) (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) (by fun_prop)
    (fun f c c' => ConvexMeasureNs166.convex_measure_le_lem_2648 c c' f s z z') ξ η
theorem matrix_linear_le_lem_1874 (h : dist z z' * norm_integral_eq_of_measurable_lem ξ ≤ convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ) :
    dist z z' * tensorLiouvilleDef_126 ξ η ≤ norm_integral_eq_of_measurable_lem ξ * (convex_measure_le_lem_46 s z' η - convex_measure_le_lem_46 s z η) := by
  rcases (convex_measure_eq_zero_lem_728 ξ).eq_or_lt with h0 | h0
  · obtain rfl := convex_measure_iff_lem_82.1 h0.symm; simp
  have e := convex_measure_le_lem_2010 ((dist z z' / norm_integral_eq_of_measurable_lem ξ).toNNReal • ξ) η s z z'
  have hΔ : convex_measure_le_lem_46 s z' ξ - convex_measure_le_lem_46 s z ξ = dist z z' * norm_integral_eq_of_measurable_lem ξ := le_antisymm (by simpa [dist_comm] using matrix_linear_le_lem_2242 ξ s z' z) h
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_6884, convex_measure_lt_lem_58, convex_measure_lt_lem_58, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / norm_integral_eq_of_measurable_lem ξ * (dist z z' * norm_integral_eq_of_measurable_lem ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
theorem matrix_eq_lem_2718 : (ξ.hom φ hφ).convex_measure_eq_lem_120 s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (ξ.convex_measure_eq_lem_120 s) := rfl
theorem convex_measure_eq_lem_1708 : convex_measure_le_lem_46 s (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) (ξ.hom φ hφ) = convex_measure_le_lem_46 s z ξ := by
  rw [convex_measure_le_lem_46, convex_measure_le_lem_46, hom, FilteredRingGrading.convex_measure_eq_lem_6452]; exact congrArg (FilteredRingGrading.integralDef_30 · ξ) (funext (ConvexMeasureNs1758.convex_measure_eq_lem_1708 φ hφ s z))
end
theorem convex_measure_eq_lem_1338 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (γ • s) := rfl
theorem convex_measure_eq_lem_6728 [DecidableEq K] (γ : GL (Fin 2) K) : tensorLiouvilleDef_126 (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) (η.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = tensorLiouvilleDef_126 ξ η ∧ (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).PolynomialRingsNs64 = ξ.PolynomialRingsNs64 ∧
    convex_measure_le_lem_46 s z (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = convex_measure_le_lem_46 (γ • s) z ξ := by
  refine ⟨FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (fun a b => (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).map_inf a b) ξ η,
    lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_le_lem_2198 γ _, ?_⟩
  exact (FilteredRingGrading.convex_measure_eq_lem_6452 _ _ _ _ ξ).trans (congrArg (FilteredRingGrading.integralDef_30 · ξ) (funext (ConvexMeasureNs1758.convex_measure_eq_lem_2664 γ s z)))
theorem convex_measure_eq_lem_5028 : ξ.convexMeasureDef_12.convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (Λ.up 1 s) := FilteredRingGrading.ext (funext fun _ => ConvexMeasureNs1758.convex_measure_eq_lem_6472 _ s)
theorem convex_measure_eq_lem_4434 : tensorLiouvilleDef_126 ξ.convexMeasureDef_12 η.convexMeasureDef_12 = tensorLiouvilleDef_126 ξ η ∧ ξ.convexMeasureDef_12.PolynomialRingsNs64 = Λ.q * ξ.PolynomialRingsNs64 ∧
    convex_measure_le_lem_46 s ((Λ.q : ℝ≥0) • z) ξ.convexMeasureDef_12 = Λ.q * convex_measure_le_lem_46 (Λ.up 1 s) z ξ := by
  refine ⟨FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (fun a b => ConvexMeasureNs1758.convexMeasureDef_12.map_inf a b) ξ η, ?_, ?_⟩
  · rw [PolynomialRingsNs64, PolynomialRingsNs64, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_eq_lem_5776 _
  · exact (FilteredRingGrading.convex_measure_eq_lem_6452 _ _ _ _ ξ).trans
      ((congrArg (FilteredRingGrading.integralDef_30 · ξ) (funext (ConvexMeasureNs1758.convex_measure_eq_lem_762 s z))).trans (FilteredRingGrading.measurable_integral_iff_lem _ _ ξ))
theorem convex_measure_le_lem_1676 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) :
    tensorLiouvilleDef_126 ξ η ≤ tensorLiouvilleDef_126 (ξ.core_arithmetic_le_of_poly_lem_2 d) (η.core_arithmetic_le_of_poly_lem_2 d) ∧ norm_integral_eq_of_measurable_lem (ξ.core_arithmetic_le_of_poly_lem_2 d) = norm_integral_eq_of_measurable_lem ξ :=
  FilteredRingGrading.convex_measure_le_lem_168 (ConvexMeasureNs1758.core_arithmetic_le_of_poly_lem_2 d) (ConvexMeasureNs1758.convex_measure_eq_lem_3512 d) (ConvexMeasureNs1758.tendsto_eq_lem_520 d) ξ η
end ConvexMeasureNs1422
end ConvexMeasureNs2026
end PlacedTensorLiouville
