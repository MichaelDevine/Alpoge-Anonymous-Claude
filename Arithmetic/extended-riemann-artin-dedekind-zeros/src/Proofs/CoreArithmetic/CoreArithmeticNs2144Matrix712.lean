module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950

variable {k : ℕ} (node : Fin k → ℤ)

def matrixDef_712 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def matrixDef_336 (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n matrix_eq_lem_2552 => (Polynomial.X ^ (matrix_eq_lem_2552.2 : ℕ) * polyProdDef_16 node ^ (matrix_eq_lem_2552.1 : ℕ)).coeff n

def sumDef_528 (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144
