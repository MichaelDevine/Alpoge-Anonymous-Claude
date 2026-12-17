module
public import Proofs.Galois.GaloisIntermediateFieldNumberField3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly12
public import Proofs.Galois.GaloisIntermediateFieldAlgHom
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe2
public import Proofs.NumberField.NumberFieldFinrankIdealMem2
public import Proofs.NumberField.NumberFieldFinrankIdeal9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_19610 (h : galoisNumberFieldFinrankDef_18) : intermediateFieldNumberFieldFinrankDef_40 :=
  aux_lem_634 aux_lem_6110 aux_lem_9377
    aux_lem_9978 aux_lem_20650 aux_lem_19044 h

theorem aux_lem_17515 (hT : numberFieldMatrixFinrankDef_14) (hA : intermediateFieldNumberFieldMatrixDef_3)
    (h : galoisNumberFieldFinrankDef_18) : intermediateFieldNumberFieldMatrixDef_4 :=
  aux_lem_2927 hT hA (aux_lem_19610 h)

end aux_sym_5167.aux_sym_6953
