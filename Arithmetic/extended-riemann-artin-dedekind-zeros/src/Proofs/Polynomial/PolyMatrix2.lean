module

public import Proofs.Polynomial.PolyMatrixDetEq23
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Polynomial.PolyMatrixDetIff7

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 Polynomial

section Ring
variable {R : Type} [CommRing R]

def polyDef_48 (p : R × R) : R[X] := C p.1 * X + C p.2

theorem poly_le_lem_158 (p : R × R) : (polyDef_48 p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def aux_sym_5633 (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem eq_of_matrix_lem_57 (γ : Matrix (Fin 2) (Fin 2) K) : aux_sym_10033.matrixDef_277 γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [aux_sym_10033.matrixDef_277]

end Field

end aux_sym_9833
