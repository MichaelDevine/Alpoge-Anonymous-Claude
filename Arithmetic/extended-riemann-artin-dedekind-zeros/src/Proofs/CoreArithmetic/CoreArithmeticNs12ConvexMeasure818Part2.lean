module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370NormalIntegralEq254
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs668
open MatrixLinearNs370
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]

private theorem convex_measure_prop_lem_818 {I : Finset CombinatoricsGraphNs16} {x x' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') {U : W.M.Sub Unit} (hU : U ∈ IsDisjointAbsExistsPred W I) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, ConvexMeasureConeNs26 I y → ∀ a, ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ y.step a) = ConvexMeasureNs826.matrixLinearDef_900 U * ConvexMeasureNs826.matrixLinearDef_900 (y.step a) := fun hy a => by
    have := convex_measure_prop_lem_1552 hU (hy.IsTensorLiouvilleLtPred hd.symm a)
    rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262, inf_comm, mul_comm] at this
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, convex_measure_eq_lem_2698 (indep hx), convex_measure_eq_lem_2698 (indep hx'), h.integrable_integral_eq_of_tendsto_lem]
  ring

private theorem convex_measure_eq_lem_4306 {I : Finset CombinatoricsGraphNs16} {x x' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') {S : W.M.Sub Unit} (hS : ConvexMeasureNs1804 W I S) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      FilteredRingGrading.ConvexMeasureShiftNs2 x x' U ↔ FilteredRingGrading.ConvexMeasureShiftNs2 (x.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) (x'.convex_measure_eq_lem_126 (-(-x.integrable_integral_eq_of_tendsto_lem))) U := fun {U} => by
    rw [FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_5708]
    constructor <;> intro e <;> linarith
  have mass : mass_2 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (ConvexMeasureNs826.matrix_linear_prop_lem_266 (h.convex_measure_eq_lem_126 _) ?_ (fun U hU => shift.1 (convex_measure_prop_lem_818 h hx hx' hU)) hS)
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_802, mass]
  ring

end CoreArithmeticNs668

theorem core_arithmetic_eq_lem_654 : CoreArithmeticNs668 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up deriv_norm_integral_le_lem_2
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.abs_eq_lem_368]
  obtain ⟨d, on⟩ := S.abs_exists_lem_318 ok hN
  exact fun t => CoreArithmeticNs668.convex_measure_eq_lem_4306 n.matrix_linear_eq_lem_3368 up deriv_norm_integral_le_lem_2 (on.IsTensorLiouvilleLtPred prime_disjoint_ne_lem t)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
