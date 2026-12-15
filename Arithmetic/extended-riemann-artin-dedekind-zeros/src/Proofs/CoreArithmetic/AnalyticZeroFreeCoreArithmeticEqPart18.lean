module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart40
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville ConvexMeasureNs2062

theorem core_arithmetic_eq_lem_3428 {L L' : Type} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] {x : FilteredRingGrading L} {y : FilteredRingGrading L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 :=
  FilteredRingGrading.convex_measure_eq_of_tendsto_lem_10 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end AnalyticZeroFree
