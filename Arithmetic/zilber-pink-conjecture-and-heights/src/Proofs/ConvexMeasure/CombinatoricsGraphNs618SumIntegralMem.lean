module
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodMem34
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMemZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEqCont

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem sum_integral_mem_of_zmod_lem_2 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ ConvexMeasureFrameNs.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 :=
  ConvexMeasureNs1284.integral_eq_of_zmod_lem B N d c hd hc hy s

end AnalyticZeroFree.Cone
