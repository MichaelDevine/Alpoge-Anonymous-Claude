module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart52
public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

structure MatrixLinearNs112 (A : ConvexMeasureNs210 ℚ) {T : Closed2} (b : ConvexMeasureNs1244 A.M T) (K : Type) [Field K] where
  res : ConvexMeasureNs210 K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  convex_measure_eq_lem_6836 : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := res.M) (red S) = ConvexMeasureNs826.matrixLinearDef_900 S
  artin_galois_mem_lem_548 : ∀ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) a, x.CombinatoricsGraphNs34 → red ((A.F x).step a) = (res.F x).step a
  convex_measure_eq_zero_lem_36 : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  matrix_linear_eq_of_finrank_lem_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.convex_measure_eq_lem_4092 S' : A.M.Sub (ι ⊕ κ)) = (red S).convex_measure_eq_lem_4092 (red S')
  convex_measure_le_of_matrix_lem_34 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (matrixMatrixDef_262 _ t) ≤ red (S.map (matrixMatrixDef_262 ℚ t)) ∧
    res.M.rel (red (S.map (matrixMatrixDef_262 ℚ t))) ((red S).map (matrixMatrixDef_262 _ t)) ≤
      T.rel (b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t))) ((b.IsPolynomialRingsExistsPred102 S).map t)

end PlacedTensorLiouville
