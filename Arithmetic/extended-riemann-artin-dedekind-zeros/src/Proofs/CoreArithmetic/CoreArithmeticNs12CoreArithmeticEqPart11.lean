module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem core_arithmetic_eq_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) (h : SchemesCurvesNs400) {a : IsSubmoduleIffPred42 p m} (ha : IsPrimeIffPred22 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a j) = S.G (artinGaloisDef_1432 U) (m + 1) j (convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a j), S.matrix_linear_eq_lem_13140 ok.pf ha hj, (S.convex_measure_le_lem_3974 ok.pf hj).eqv h _ (matrix_linear_eq_lem_4522 ha)]

theorem core_arithmetic_eq_lem_20852 : IsPrimeLePred110 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj core_arithmetic_eq_lem_15176
  rw [core_arithmetic_eq_of_prime_lem_64 S ok ι h ha hj, core_arithmetic_eq_lem_15176]
  exact ((one_smul _ _).symm.trans (core_arithmetic_eq_of_prime_lem_64 S ok ι 1 ha' hj)).symm

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
