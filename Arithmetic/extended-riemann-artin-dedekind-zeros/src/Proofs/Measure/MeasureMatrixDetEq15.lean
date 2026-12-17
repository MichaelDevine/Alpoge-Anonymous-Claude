module

public import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasurePolyMatrixEq16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureMatrixNs45

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem eq_of_matrix_det_lem_2 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (g : auxDef_4947)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hgy : ∀ v, aux_sym_10033.AuxNs2652 (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => g • y v) R hgy).aux_sym_228.aux_sym_347 p = g • (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_228.aux_sym_347 p := by
  exact aux_sym_10033.aux_eq_lem_1171 (w.A.act.hom g) (w.A.fld_1840 g Unit) (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy)
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end aux_sym_10207.MeasureMatrixNs45
