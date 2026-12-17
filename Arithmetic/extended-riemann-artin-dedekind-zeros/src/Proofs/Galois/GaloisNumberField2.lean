module
public import Proofs.Matrix.MatrixFilterEnnreal
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_7224 (h : Ext L) : auxDef_3687 h.W := h.dense

def auxDef_8594 (h : Ext L) : aux_sym_10207.FinsetStruct h where
  φ := auxDef_12312 (aux_lem_7224 h)
  spec := eq_of_finset_lem_406 (aux_lem_7224 h)

end aux_sym_10207.AuxNs1824
