module

public import Proofs.Galois.GaloisNumberField7
public import Proofs.Galois.GaloisNumberFieldAlgHom10
public import Proofs.Galois.GaloisNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_10207

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_21040 (hw : aux_sym_9833.Field.AuxNs305.galoisNumberFieldDef_2 L) (hq : logSumDef_28) (hl : algHomExpLogDef L) :
    logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L) :=
  aux_lem_6060 L hw (of_galois_number_field_lem_10 L) (aux_lem_6103 L hq (of_galois_number_field_lem_10 L)) hl

end aux_sym_10207
