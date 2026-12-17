module

public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.NnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem eq_of_nnreal_lem_146 (c : ℝ≥0) (y : AuxStruct302 w Γ) : aux_sym_1607 (y.smul c) = c * aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs with h
  · exact aux_sym_10020.aux_eq_lem_14871 c (y.Y h.choose)
  · simp

end aux_sym_10207.AuxNs259.NnrealNs4
