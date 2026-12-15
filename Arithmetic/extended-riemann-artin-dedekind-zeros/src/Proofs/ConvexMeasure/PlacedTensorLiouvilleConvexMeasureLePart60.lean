module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart11
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLevelCoreArithmeticLePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1758
theorem convex_measure_le_lem_2252 (s : OnePoint K) (z : M.F) : ∃ c : ConvexMeasureNs1758 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.convexMeasureDef_384 Λ f s z) ∧
      ∀ x y, c x - c y ≤ norm_integral_eq_of_measurable_lem z * √(ConvexMeasureNs2062.convexMeasureDef_34 x y) :=
  CoreArithmeticLevelNs2.core_arithmetic_eq_lem_7488 s z
def convex_measure_le_lem_46 (s : OnePoint K) (z : M.F) : ConvexMeasureNs1758 Λ M → ℝ := (convex_measure_le_lem_2252 s z).choose
theorem convex_measure_eq_lem_1518 (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    convex_measure_le_lem_46 s z (gen Λ f 𝔟 h) = 𝔟.convexMeasureDef_384 Λ f s z :=
  (convex_measure_le_lem_2252 s z).choose_spec.1 ..
theorem matrix_linear_le_lem_660 (s : OnePoint K) (z : M.F) (x y : ConvexMeasureNs1758 Λ M) :
    convex_measure_le_lem_46 s z x - convex_measure_le_lem_46 s z y ≤ norm_integral_eq_of_measurable_lem z * √(ConvexMeasureNs2062.convexMeasureDef_34 x y) :=
  (convex_measure_le_lem_2252 s z).choose_spec.2 ..
private theorem convex_measure_le_lem_4172 (s) (z : M.F) : CoreArithmeticLevelNs2.CoreArithmeticLevelNs s z (convex_measure_le_lem_46 (Λ := Λ) s z) :=
  (convex_measure_le_lem_2252 s z).choose_spec
theorem core_arithmetic_le_lem_900 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    matrix_linear_le_lem_12 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) :=
  CoreArithmeticLevelNs2.core_arithmetic_le_lem_900 ..
theorem convex_measure_eq_zero_lem_658 (S : M.Sub Unit) : matrix_linear_le_lem_12 (IsAbelianHeightsLePred24 Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [CoreArithmeticLevelNs2.core_arithmetic_eq_lem_2462]
  exact (CoreArithmeticLevelNs2.core_arithmetic_le_lem_900 ..).trans (by simp [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2])
theorem core_arithmetic_le_of_tendsto_lem_14 (x : ℕ → ConvexMeasureNs1758 Λ M) (y : ConvexMeasureNs1758 Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, matrix_linear_le_lem_12 (x i) ≤ c) : matrix_linear_le_lem_12 y ≤ c :=
  CoreArithmeticLevelNs2.core_arithmetic_le_of_tendsto_lem_14 _ _ _ h hc
theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (x : ConvexMeasureNs1758 Λ M) (h : matrix_linear_le_lem_12 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔟 ε ∧ 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ (matrix_linear_le_lem_12 x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((CoreArithmeticLevelNs2.polynomial_rings_prop_of_mvpoly_poly_lem_470 x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (CoreArithmeticLevelNs2.abs_iff_lem_180 hc).2 hd, hq⟩
theorem abs_le_lem_768 (x y : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) ≤ matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y :=
  CoreArithmeticLevelNs2.abs_le_lem_768 ..
theorem drop (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (T : Finset (OnePoint K)) :
    matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y :=
  CoreArithmeticLevelNs2.drop ..
theorem convex_measure_eq_zero_lem_108 (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    convex_measure_le_lem_46 s z (IsAbelianHeightsLePred24 Λ S) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z :=
  (convex_measure_le_lem_4172 s z).IsAbelianHeightsLePred24 S
theorem matrix_linear_eq_zero_lem_292 (s : OnePoint K) (x : ConvexMeasureNs1758 Λ M) : convex_measure_le_lem_46 s (0 : M.F) x = 0 :=
  (convex_measure_le_lem_4172 s 0).mvpoly_poly_eq_lem_20 x
theorem matrix_linear_eq_lem_2216 (s : OnePoint K) (z : M.F) (a : ℝ) (x : ConvexMeasureNs1758 Λ M) :
    convex_measure_le_lem_46 s (z.convex_measure_eq_lem_126 a) x = convex_measure_le_lem_46 s z x + a * val x :=
  (convex_measure_le_lem_4172 s z).convex_measure_eq_lem_126 (convex_measure_le_lem_4172 s (z.convex_measure_eq_lem_126 a)) x
theorem matrix_linear_le_lem_1258 (s : OnePoint K) {x y : ConvexMeasureNs1758 Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    convex_measure_le_lem_46 s z x - convex_measure_le_lem_46 s z y ≤ convex_measure_le_lem_46 s z' x - convex_measure_le_lem_46 s z' y :=
  (convex_measure_le_lem_4172 s z).core_arithmetic_le_lem_6132 (convex_measure_le_lem_4172 s z') h hz
theorem matrix_linear_eq_lem_6754 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) : convex_measure_le_lem_46 s z x = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.1 s)) z :=
  (convex_measure_le_lem_4172 s z).core_arithmetic_eq_lem_70 h₀ h₁ x
end ConvexMeasureNs1758
end ConvexMeasureNs2026
end PlacedTensorLiouville
