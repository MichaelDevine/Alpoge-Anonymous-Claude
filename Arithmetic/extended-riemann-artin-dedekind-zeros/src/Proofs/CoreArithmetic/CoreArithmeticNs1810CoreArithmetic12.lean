module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.MatrixLinear.CoreArithmeticNs1810CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def coreArithmeticDef_12 (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def core_arithmetic_prop_of_matrix_log_lem (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.MatrixLinearNs1918))) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  Matrix.of fun n artinGaloisDef_1574 => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.coreArithmeticDef_12 c n) artinGaloisDef_1574.2 : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def IsMatrixLtPred14 (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.MatrixLinearNs1918))) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  Matrix.of fun m artinGaloisDef_1574 => if (m : ℕ) < n then F.core_arithmetic_prop_of_matrix_log_lem a c m artinGaloisDef_1574 else 0

def matrixDef_382 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.MatrixLinearNs1918))) : Matrix Unit (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  Matrix.of fun _ artinGaloisDef_1574 => F.core_arithmetic_prop_of_matrix_log_lem a c n artinGaloisDef_1574

def CombinatoricsGraphNs172 (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k) :=
  F.S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (F.IsMatrixLtPred14 a c n) ⊥

def PolynomialRingsChainNs4 (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.coreArithmeticDef_12 c m) + 1)

def PolynomialRingsNs64 (a : ℕ) : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  diagonal fun artinGaloisDef_1574 => (a : ℚ) ^ (-((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ))

def coreArithmeticDef_2900 (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.IsConvexMeasureExistsPred2 a w).1 : ℚ), ((F.IsConvexMeasureExistsPred2 a w).2 : ℚ))

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
