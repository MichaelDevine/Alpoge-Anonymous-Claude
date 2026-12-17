module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureIntegralEventually2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs5984

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_7262 (w : aux_sym_9833.AuxNs1686) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    aux_sym_2804 y ≤ R :=
  AuxNs6519.aux_le_lem_1753 w.A.mass hR hy.range

end aux_sym_10207.AuxNs259.AuxNs5984
