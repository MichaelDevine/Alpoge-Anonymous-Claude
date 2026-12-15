module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleSumEq1554
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart25

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem convex_measure_le_lem_840 (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : CoreArithmeticNs2430 M) :
    D.matrixLinearDef_38.convexMeasureDef_492 c / ξ ≤ c.convex_measure_le_lem_46 g (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) :=
  CoreArithmeticNs112.convex_measure_le_lem_840 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem matrix_linear_le_lem_368 (hM : M.mass_2 = 1) (D : Data2 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.MatrixLinearNs2764 (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : ConvexMeasureNs836 z' R') : let x := (D.convex_measure_eq_lem_120 (-g 0 1, g 0 0)).matrix_linear_eq_lem_3254
    norm_integral_eq_of_measurable_lem x ^ 2 / ξ - dist z'.matrix_linear_eq_lem_3254 (ξ⁻¹ • x) * norm_integral_eq_of_measurable_lem x ≤
      (D.h hM).matrixDef_630 g z' R' - z'.integrable_integral_eq_of_tendsto_lem * ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem := by
  intro x
  have h_step_hyp_26934 : D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) = D.convex_measure_eq_lem_120 (-g 0 1, g 0 0) := D.convex_measure_ne_zero_lem_170 hoff
  have h_eq_hyp_8354 : (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).integrable_integral_eq_of_tendsto_lem = ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem := D.sum_eq_lem_2154 hoff.1
  have key := CoreArithmeticNs112.convex_measure_le_lem_3520 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [CoreArithmeticNs2430.matrix_linear_eq_lem_8522 hg _ hz, h_eq_hyp_8354, h_step_hyp_26934] at key
  change _ ≤ D.matrixLinearDef_38.matrixDef_630 g z' R' - _
  linarith
theorem convex_measure_eq_lem_2036 (Λ : ConvexMeasureNs412 K) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = (Λ.q : ℝ≥0) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.det_deriv_iff_lem] using
    CoreArithmeticNs112.core_arithmetic_eq_lem_24098 (CoreArithmeticNs112.abs_eq_lem_980 Λ) D D' (fun v a => (hg v a).trans (Λ.det_deriv_iff_lem _)) hz hp
theorem convexMeasureDef_12 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data2 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = ((P : ℝ≥0) ^ i) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [CoreArithmeticNs112.core_arithmetic_eq_lem_24098 (CoreArithmeticNs112.prime_lt_lem_6 (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end ConvexMeasureNs2026
end PlacedTensorLiouville
