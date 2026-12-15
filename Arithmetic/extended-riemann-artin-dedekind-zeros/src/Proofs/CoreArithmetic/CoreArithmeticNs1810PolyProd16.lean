module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810Tor
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

variable {k : ℕ} (node : Fin k → ℤ)

def polyProdDef_16 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def polyMatrixProdDef (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def IsPolynomialRingsExistsPred124 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv matrix_eq_lem_2552 =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (matrix_eq_lem_2552.2 : ℕ) * polyProdDef_16 node ^ (matrix_eq_lem_2552.1 : ℕ))).coeff mv.1

def IsCombinatoricsGraphIffPred (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ polyProdDef_16 node ^ j) %ₘ polyProdDef_16 node

def PolynomialRingsNs1260 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun matrix_eq_lem_2552 mv =>
    (IsCombinatoricsGraphIffPred node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * polyMatrixProdDef node mv.2 ^ (2 * b))
      matrix_eq_lem_2552.1).coeff matrix_eq_lem_2552.2

variable {A : MatrixLinearNs110}

def coreArithmeticDef_1480 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U v)

def coreArithmeticDef_778 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) V

def ArtinGaloisNs2456 (d : ConvexMeasureNs62 A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
