module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

def matrixPrimeAbsDef {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (N : ℕ → ConvexMeasureCellNs8 M) (p D : ℕ) (t : Kˣ) : ℕ → (TensorLiouvilleTellNs M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * matrixPrimeAbsDef N p D t j

def IsMatrixPrimeLtPred {p : ℕ} [Fact p.Prime] (r : ℕ) (t : WittSubspaceNs46 p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * matrixDef_820 r (1 : WittSubspaceNs46 p) i l else matrixDef_820 r (1 : WittSubspaceNs46 p) i l

theorem convex_measure_eq_lem_5904 {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    (N : ℕ → ConvexMeasureCellNs8 M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (matrixPrimeAbsDef N p D t j) = matrixPrimeAbsDef (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [matrixPrimeAbsDef]
  | succ j ih =>
    simp only [matrixPrimeAbsDef, map_mul, map_pow, ih]
    rw [ConvexMeasureCellNs8.convex_measure_eq_lem_3018 (N j) h p D t]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
