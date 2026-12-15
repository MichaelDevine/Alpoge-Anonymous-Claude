module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

abbrev ConvexMeasureNs1988 (M : ConvexMeasureNs826.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def ConvexMeasureNs1988.ConvexMeasureNs82 (a : ConvexMeasureNs1988 M) : Prop := ∀ α β e, (a e).map (matrixDef_328 α β e) ≤ a (e + 1)
def ConvexMeasureNs1988.IsSaturated (a : ConvexMeasureNs1988 M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = a e
def ConvexMeasureNs1988.IsMatrixProdNeZeroPred (a : ConvexMeasureNs1988 M) : ConvexMeasureNs1988 M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def IsCoreArithmeticExistsPred22 (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def ConvexMeasureNs1988.pull (q : ℕ) (a : ConvexMeasureNs1988 M) : ConvexMeasureNs1988 M := fun e => ⨅ r : Fin q, (a _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K q r e)
end ConvexMeasureNs2026
end PlacedTensorLiouville
