module

public import Proofs.Galois.GaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldAlgHom13
public import Proofs.Galois.GaloisNumberFieldNnreal4
public import Proofs.Measure.MeasureIntegralComplex22

@[expose] public section

noncomputable section

namespace aux_sym_10207

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_lem_16960 (hw : aux_sym_9833.Field.AuxNs305.galoisNumberFieldDef_2 L) (hq : logSumDef_28)
    (hD : Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L))) : logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L) :=
  aux_lem_21040 L hw hq
    (aux_lem_31777 L (of_galois_number_field_lem_10 L) AuxNs1824.aux_lem_2453 (aux_lem_24356 (aux_sym_9833.aux_lem_678 L) hD))

end aux_sym_10207
