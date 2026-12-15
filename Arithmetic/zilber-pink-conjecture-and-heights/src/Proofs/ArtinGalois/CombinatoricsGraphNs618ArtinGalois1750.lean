module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2212
open ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem artin_galois_prop_lem_1750 {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') : h.W.ConvexMeasureNs104 (S.convex_measure_eq_lem_4092 S') := by
  exact CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS'

theorem artin_galois_prop_lem_552 {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.ConvexMeasureNs104 (U j)) :
    h.W.ConvexMeasureNs104 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) := by
  exact ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 hU

theorem artin_galois_prop_lem_1322 {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.ConvexMeasureNs104 U) :
    h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.pow κ U) := by
  rw [← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576]
  exact ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => hU

end ArtinGaloisNs2212
end AnalyticZeroFree.Field
