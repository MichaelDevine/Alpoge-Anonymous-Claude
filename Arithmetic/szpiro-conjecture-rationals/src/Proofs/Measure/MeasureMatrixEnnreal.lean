module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
noncomputable def matrixDef_349 (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℝ)] (by simp [Matrix.det_fin_two, NeZero.ne])

theorem matrix_eq_lem_256 (p : ℕ) [NeZero p] :
    ((matrixDef_349 p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, (p : ℝ)] :=
  rfl

end AuxNs3019
