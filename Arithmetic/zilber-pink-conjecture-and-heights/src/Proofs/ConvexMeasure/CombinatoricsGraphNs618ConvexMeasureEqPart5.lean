module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1348
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

theorem convex_measure_eq_lem_722 {N' : Finset (OnePoint (AlgClosureLoc6 p))} {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ N')
    (z : OnePoint (AlgClosureLoc6 p) → M.F) (x : M.F) (ξ : CurveReduction p M) [DecidableEq (OnePoint (AlgClosureLoc6 p))] :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (insert s N') (Function.update z s x) ξ = ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 s x ξ := by
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', ConvexMeasureNs1422.convex_measure_le_lem_46 w (Function.update z s x w) ξ = ∑ w ∈ N', ConvexMeasureNs1422.convex_measure_le_lem_46 w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end AnalyticZeroFree.Cone.ConvexMeasureNs1348
