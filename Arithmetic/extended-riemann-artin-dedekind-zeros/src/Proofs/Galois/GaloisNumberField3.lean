import Proofs.Galois.GaloisNumberFieldFinrank3
import Proofs.General.AuxLemmas1434
import Proofs.NumberField.NumberFieldMod50

namespace aux_sym_10207.Classical

theorem aux_lem_13702 (h_step_2868 : aux_sym_9833.numberFieldDef_166) : numberFieldComplexDerivDef_5 :=
  aux_lem_18861 AuxNs288.aux_sym_340.aux_sym_8944 h_step_2868

theorem aux_lem_26290 (h_step_2868 : aux_sym_9833.numberFieldDef_166) : ArtinQuotientZeroConditions :=
  aux_lem_12081 aux_lem_8672 AuxNs288.aux_sym_340.aux_lem_31251 AuxNs288.aux_sym_340.aux_sym_8944 AuxNs288.aux_sym_340.aux_lem_10602 h_step_2868

theorem of_galois_number_field_lem_2 (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldAlgHomDef :=
  of_galois_number_field_lem_25 aux_lem_8672 AuxNs288.aux_sym_340.aux_lem_31251 AuxNs288.aux_sym_340.aux_sym_8944 AuxNs288.aux_sym_340.aux_lem_10602 h_step_2868 hQ

theorem of_galois_number_field_lem_18 (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldFinrankDef_20 :=
  of_galois_number_field_lem_17 aux_lem_8672 AuxNs288.aux_sym_340.aux_lem_31251 AuxNs288.aux_sym_340.aux_sym_8944 AuxNs288.aux_sym_340.aux_lem_10602 h_step_2868 hQ

theorem of_galois_number_field_lem_3 (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldSubmoduleDef :=
  of_galois_number_field_lem_21 aux_lem_8672 AuxNs288.aux_sym_340.aux_lem_31251 AuxNs288.aux_sym_340.aux_sym_8944 AuxNs288.aux_sym_340.aux_lem_10602 h_step_2868 hQ

end aux_sym_10207.Classical
