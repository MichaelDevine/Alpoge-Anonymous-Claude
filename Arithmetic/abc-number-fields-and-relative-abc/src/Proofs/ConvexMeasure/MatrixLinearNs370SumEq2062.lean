module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumLe4
public import Proofs.ConvexMeasure.MatrixLinearNs370CombinatoricsGraphEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart12
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmod
import Proofs.CoreArithmetic.MatrixLinearNs370ContinuitySumMem1940

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.sum_eq_lem_2062 (P : Plane p M) : P.ConvexMeasureNs86.integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem :=
  CoreArithmeticContinuityNs.sum_eq_lem_2062 P P.combinatorics_graph_eq_of_zmod_lem_98
theorem Plane.sum_eq_lem_878 (P : Plane p M) : ∑ j, (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem + ∑ a, ∑ b, (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem =
    (p + 1) * (P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem) := CoreArithmeticContinuityNs.sum_eq_lem_878 P
theorem Plane.count_2 (P : Plane p M) : ∑ j, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) ^ 2 -
    p * (norm_integral_eq_of_measurable_lem P.c.z ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (P.z j a) ^ 2) ≤ norm_integral_eq_of_measurable_lem P.ConvexMeasureNs86 ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.sum_le_lem_4.and P.IsAbsPropPred).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.sum_eq_lem_2062
  have hP := P.sum_eq_lem_878
  simp only [polynomialRingsDef_558, matrixPrimeZmodDef, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem =
      (p + 1) * (P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem) - ∑ j, (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem CombinatoricsGraphNs350 (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z
    let h_step_hyp_24070 : M.F := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z'
    ∑ j, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j)) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 z a b)) ^ 2 -
        p * (norm_integral_eq_of_measurable_lem z₀ ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (z j a) ^ 2) ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun j => (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j)).convexMeasureDef_436 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • h_step_hyp_24070) ^ 2 := CoreArithmeticContinuityNs.core_arithmetic_le_of_sum_zmod_lem Plane.count_2 Plane.combinatorics_graph_eq_of_zmod_lem_98 f c z s
end PlacedTensorLiouville.MatrixLinearNs370
