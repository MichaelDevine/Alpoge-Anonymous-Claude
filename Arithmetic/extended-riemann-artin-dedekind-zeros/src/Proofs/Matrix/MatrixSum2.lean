module

public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixFilterLe7
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureIntegralMatrix9

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix

variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.matrixLogDef_4 S t - d.deg S + d.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def matrixDef_88 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def matrixDef_270 {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def sumDef_147 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.matrixLogDef_4 (matrixDef_88 G j) (matrixDef_270 (κ := κ) j)

end aux_sym_10207.aux_sym_4778
