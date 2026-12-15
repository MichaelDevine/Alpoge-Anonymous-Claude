module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart5

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville Polynomial

section Ring
variable {R : Type} [CommRing R]

def IsNatDegLePred6 (p : R × R) : R[X] := C p.1 * X + C p.2

theorem matrix_nat_deg_le_lem_8 (p : R × R) : (IsNatDegLePred6 p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def finPlaceAbsDef (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem core_arithmetic_eq_of_matrix_lem_54 (γ : Matrix (Fin 2) (Fin 2) K) : ConvexMeasureNs2026.matrixDef_736 γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [ConvexMeasureNs2026.matrixDef_736]

end Field

end AnalyticZeroFree
