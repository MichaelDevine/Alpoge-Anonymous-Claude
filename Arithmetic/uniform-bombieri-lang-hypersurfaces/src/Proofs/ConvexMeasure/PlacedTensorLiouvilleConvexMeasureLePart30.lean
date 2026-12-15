module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart41
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearExists

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1422
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : ConvexMeasureNs1422 Λ M}
theorem convex_measure_le_lem_2572 (ξ η : ConvexMeasureNs1422 Λ M) : PolynomialRingsNs64 (ξ ⊞₂ η) ≤ ξ.PolynomialRingsNs64 + η.PolynomialRingsNs64 := by
  by_cases h : ξ.PolynomialRingsNs64 + η.PolynomialRingsNs64 = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := ConvexMeasureNs948.convex_measure_le_lem_2942 ∅ (fun _ => 0) hξ hη
  simp only [PolynomialRingsLemmasNs, matrix_linear_le_lem_12, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem ConvexMeasureNs310.box (h : ξ.ConvexMeasureNs310) (h' : η.ConvexMeasureNs310) : ConvexMeasureNs310 (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (convex_measure_le_lem_2572 ξ η)
theorem ConvexMeasureNs310.smul (h : ξ.ConvexMeasureNs310) (a : ℝ≥0) : ConvexMeasureNs310 (a • ξ) :=
  (sum_eq_lem_966 ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem convex_measure_le_lem_2942 (h : ξ.ConvexMeasureNs310) (h' : η.ConvexMeasureNs310) : PolynomialRingsLemmasNs N z ξ + PolynomialRingsLemmasNs N z η ≤ PolynomialRingsLemmasNs N z (ξ ⊞₂ η) :=
  (ConvexMeasureNs948.convex_measure_le_lem_2942 N z h h').2
theorem sum_mem_lem_910 (a : ℝ≥0) (ξ : ConvexMeasureNs1422 Λ M) : PolynomialRingsLemmasNs N z (a • ξ) = a * PolynomialRingsLemmasNs N z ξ := by
  simp only [PolynomialRingsLemmasNs, matrix_linear_le_lem_12, convex_measure_lt_lem_58, sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem sum_le_lem_1438 (y : M.F) : PolynomialRingsLemmasNs N z (IsAbelianHeightsLePred24 Λ y) = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) y := by
  simp only [PolynomialRingsLemmasNs, matrix_linear_le_lem_12, convex_measure_eq_zero_lem_108, convex_measure_eq_zero_lem_86, ENNReal.toReal_zero, sub_zero]
theorem convex_measure_le_lem_2018 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (h : ξ.ConvexMeasureNs310) :
    (ξ.core_arithmetic_le_of_poly_lem_2 d).ConvexMeasureNs310 ∧ PolynomialRingsLemmasNs N z ξ ≤ PolynomialRingsLemmasNs N (fun v => d.convexMeasureDef_370 (z v)) (ξ.core_arithmetic_le_of_poly_lem_2 d) := ConvexMeasureNs948.convex_measure_le_lem_2018 N z d h
structure ConvexMeasureNs996 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : ConvexMeasureNs1422 Λ M) : Prop where
  fin : h.ConvexMeasureNs310
  le : ∀ ξ : ConvexMeasureNs1422 Λ M, ξ.ConvexMeasureNs310 → PolynomialRingsLemmasNs N z ξ ≤ tensorLiouvilleDef_126 ξ h
  eq : PolynomialRingsLemmasNs N z h = norm_integral_eq_of_measurable_lem h ^ 2
variable {N z} {h h' : ConvexMeasureNs1422 Λ M}
theorem ConvexMeasureNs996.coreArithmeticDef_2430 (H : ConvexMeasureNs996 N z h) (hξ : ξ.ConvexMeasureNs310) : 2 * PolynomialRingsLemmasNs N z ξ - norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ norm_integral_eq_of_measurable_lem h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, abs_le_lem_16 ξ h]
theorem ConvexMeasureNs996.abs_le_lem_12 (H : ConvexMeasureNs996 N z h) (hξ : ξ.ConvexMeasureNs310) (h₁ : norm_integral_eq_of_measurable_lem h ^ 2 ≤ 2 * PolynomialRingsLemmasNs N z ξ - norm_integral_eq_of_measurable_lem ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.coreArithmeticDef_2430 hξ]) (sq_nonneg _)))
theorem ConvexMeasureNs996.sum_le_lem_12 (H : ConvexMeasureNs996 N z h) {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) :
    ∑ v ∈ N, ConvexMeasureNs1758.convex_measure_le_lem_46 v (z v) x - x.matrix_linear_le_lem_12.toReal ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) h :=
  (ConvexMeasureNs948.convex_measure_eq_lem_358 N z hx).ge.trans (H.le _ (ConvexMeasureNs948.convex_measure_prop_lem_1544 hx).convex_measure_eq_lem_2858)
private theorem sum_le_lem_1528 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : ConvexMeasureNs1422 Λ M) :
    (PolynomialRingsLemmasNs N z ξ - PolynomialRingsLemmasNs N z' ξ) - (PolynomialRingsLemmasNs N z η - PolynomialRingsLemmasNs N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => matrix_linear_le_lem_486 ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [PolynomialRingsLemmasNs]
  linarith
theorem ConvexMeasureNs996.integral_le_lem {z' : OnePoint K → M.F} (H : ConvexMeasureNs996 N z h) (H' : ConvexMeasureNs996 N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [sum_le_lem_1528 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, abs_le_lem_16 h h', convex_measure_eq_lem_500 h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem ConvexMeasureNs996.linearRecurrenceDef_4 {z' : OnePoint K → M.F} (H : ConvexMeasureNs996 N z h) (H' : ConvexMeasureNs996 N z' h') :
    0 ≤ norm_integral_eq_of_measurable_lem h' ^ 2 - norm_integral_eq_of_measurable_lem h ^ 2 - 2 * (PolynomialRingsLemmasNs N z' h - PolynomialRingsLemmasNs N z h) ∧
      norm_integral_eq_of_measurable_lem h' ^ 2 - norm_integral_eq_of_measurable_lem h ^ 2 - 2 * (PolynomialRingsLemmasNs N z' h - PolynomialRingsLemmasNs N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.coreArithmeticDef_2430 H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [sum_le_lem_1528 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, abs_le_lem_16 h h', convex_measure_eq_lem_500 h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end ConvexMeasureNs1422
theorem Data2.convex_measure_lt_lem_356 {k : ℕ} (D : Data2 M k) (Λ : ConvexMeasureNs412 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : ConvexMeasureNs1422.ConvexMeasureNs996 N z (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  have enum : ConvexMeasureNs948.ConvexMeasureNs44 N nd := ⟨ConvexMeasureNs948.inj_eq_lem_304 D hg, hN⟩
  have fin : (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0).ConvexMeasureNs310 := (D.matrixLinearDef_38.convex_measure_le_lem_2638 0).1
  exact ⟨fin, fun _ => ConvexMeasureNs948.convex_measure_le_lem_2920 D Λ hg enum hz,
    ((ConvexMeasureNs948.convex_measure_le_lem_2920 D Λ hg enum hz fin).trans_eq (convex_measure_eq_zero_lem_266 _)).antisymm (ConvexMeasureNs948.convex_measure_le_lem_2172 D Λ hg enum hz)⟩
end ConvexMeasureNs2026
end PlacedTensorLiouville
