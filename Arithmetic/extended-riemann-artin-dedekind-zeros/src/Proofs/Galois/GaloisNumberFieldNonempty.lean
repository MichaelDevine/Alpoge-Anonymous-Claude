import Proofs.Galois.GaloisNumberField3
import Proofs.Galois.GaloisNumberField9
import Proofs.Galois.GaloisNumberFieldLt

namespace aux_sym_10207.aux_sym_214

theorem galois_number_field_nonempty_lem (h : aux_sym_9833.Field.AuxNs305.AuxStruct208) (hq : logSumDef_28) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L) :=
  fun L _ _ _ hD => aux_lem_16960 L (aux_sym_9833.Field.AuxNs305.of_galois_number_field_lem_26 h L) hq hD

theorem aux_lem_25383 (h : aux_sym_9833.Field.AuxNs305.AuxStruct208) (hq : logSumDef_28) : galoisNumberFieldAlgHomDef :=
  aux_sym_10207.Classical.of_galois_number_field_lem_2 (aux_sym_9833.Field.AuxNs305.aux_lem_15221 h) (galois_number_field_nonempty_lem h hq)

theorem aux_lem_21809 (h : aux_sym_9833.Field.AuxNs305.AuxStruct208) (hq : logSumDef_28) : galoisNumberFieldFinrankDef_20 :=
  aux_sym_10207.Classical.of_galois_number_field_lem_18 (aux_sym_9833.Field.AuxNs305.aux_lem_15221 h) (galois_number_field_nonempty_lem h hq)

theorem aux_lem_19226 (h : aux_sym_9833.Field.AuxNs305.AuxStruct208) (hq : logSumDef_28) : galoisNumberFieldSubmoduleDef :=
  aux_sym_10207.Classical.of_galois_number_field_lem_3 (aux_sym_9833.Field.AuxNs305.aux_lem_15221 h) (galois_number_field_nonempty_lem h hq)

end aux_sym_10207.aux_sym_214
