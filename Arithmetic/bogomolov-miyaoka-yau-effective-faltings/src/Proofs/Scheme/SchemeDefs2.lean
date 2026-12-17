import Proofs.Scheme.IntegralSchemeIntermediateField

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open AuxNs9

structure AuxStruct184 : Prop where
  aux_sym_5632 : AuxNs6291.AuxNs2638
  val : Val.AuxNs263
  aux_sym_7165 : Val.valuationPolyAlgHomDef_5
  place : AuxNs1230
  fld_2074 : AuxStruct260
  fld_1256 : matrixDetSumDef_15
  rat : linIndepSumDef_2
  aux_sym_6791 : Scheme.AuxStruct70
  change : AuxNs2369.algHomDef_38
  aux_sym_9971 : Scheme.numberFieldDerivationAlgHomDef
  fld_1750 : Scheme.ringHomAlgHomComplexDef_3
  aux_sym_2496 : Scheme.AuxNs92
  fld_2239 : Scheme.algHomDef_251
  aux_sym_7349 : Scheme.finrankSubmoduleLinIndepDef_3
  aux_sym_8957 : Scheme.algHomSubfieldDef
  fld_2952 : Scheme.numberFieldDef_99
  aux_sym_8856 : Scheme.mvpolyFinrankAlgHomDef_2
  aux_sym_8097 : Scheme.AuxStruct14
  aux_sym_10633 : Scheme.AuxNs6103
  fld_2601 : Scheme.placeAlgHomDef
  aux_sym_7155 : Scheme.numberFieldDef_41

theorem aux_lem_324 (h_step_21132 : auxDef_4429) (h_step_1879 : auxDef_1053) (h_step_30248 : auxDef_6760) (h_step_41158 : auxDef_13049)
    (h_step_36793 : auxDef_4139) (h_step_8058 : auxDef_1219) (h_step_43097 : auxDef_13464) (h_step_42828 : auxDef_3400)
    (h_step_36287 : auxDef_2896) (h_step_37983 : auxDef_9134) (h_step_7718 : auxDef_646) (h_step_19637 : auxDef_3857)
    (h_step_16216 : auxDef_3097) (h_step_20409 : auxDef_10199) (h_step_13177 : auxDef_7429) (h_step_39078 : schemeDef_88)
    (h_step_7014 : schemeDef_208) (h_step_3432 : auxDef_10773) (h_step_30636 : auxDef_12244) (h_step_36205 : auxDef_10603)
    (h_step_39148 : AuxNs4113) (h_step_8452 : schemeDef_153) (h_step_52384 : auxDef_5090) (aux_sym_10184 : auxDef_10767)
    (h_step_32765 : auxDef_7179) (h_step_6947 : schemeDef_127) :
    AuxStruct184 → numberFieldDef_165 ∧ ((∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) → numberFieldPlaceMatrixDef_39 → numberFieldFinrankIdealDef_4) := fun g =>
  have h_step_12756 : aux_sym_6503 := h_step_21132 g.aux_sym_5632 g.val
  have h_step_19578 : matrixDetISupDef := h_step_1879
  have h_step_1775 : polyFinsetCardDef_3 := h_step_30248
  have h_step_54520 : auxDef_9363 := h_step_41158 g.aux_sym_5632 g.val g.fld_2074.eq h_step_1775
  have h_step_7520 : algHomDef_262 := h_step_36793 g.val g.aux_sym_7165 h_step_54520
  have h_step_41021 : AuxNs5088 := h_step_8058 g.aux_sym_5632 g.val
  have h_step_8329 : AuxNs384 := h_step_43097
  have h_step_18634 : ringHomAlgHomComplexDef_10 := h_step_42828 g.val h_step_54520 h_step_41021 h_step_8329
  have h_step_53765 : auxDef_604 := h_step_36287
  have h_step_15451 : ringHomComplexNormDef_5 := h_step_37983 g.val h_step_18634 h_step_53765
  have h_step_27814 : auxDef_6647 := h_step_7718
  have h_step_7286 : placeFinrankLogDef_6 := h_step_19637 g.place
  have h_step_41038 : matrixDetLinIndepDef := h_step_16216 g.aux_sym_5632 g.fld_2074.eq h_step_12756 h_step_19578
  have h_step_40119 : auxDef_11444 := h_step_20409 g.place h_step_7520 h_step_15451 h_step_27814 h_step_7286 h_step_41038
  have h_step_41449 : auxDef_4253 := h_step_13177 g.aux_sym_5632 g.rat
  have h_step_24968 : ringHomAlgHomComplexDef_22 := h_step_39078 g.aux_sym_6791
  have h_step_8844 : ringHomComplexDef_55 := h_step_7014 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.fld_1750 h_step_24968
  have h_step_16553 : auxDef_5947 := h_step_3432 g.aux_sym_5632 g.place g.fld_2074 g.fld_1256 h_step_12756 h_step_8844
  have h_step_14923 : auxDef_82 :=
    h_step_30636 g.aux_sym_5632 g.place g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.fld_2239 g.aux_sym_7349 g.aux_sym_8957 g.fld_2952 h_step_24968
  have h_step_16542 : auxDef_12872 := h_step_36205 g.aux_sym_6791
  have h_step_48143 : Base := h_step_39148 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097
  have h_step_48417 : placeDef_3 := h_step_8452 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_10633 g.fld_2601
  have h_step_34162 : AuxNs447 := h_step_52384 g.aux_sym_6791 g.place
  have h_step_25935 : AuxNs303 := aux_sym_10184 g.change g.place h_step_40119 h_step_14923 h_step_34162
  have h_step_8009 : numberFieldDef_165 :=
    h_step_32765 g.aux_sym_5632 g.change g.place h_step_40119 h_step_41449 h_step_16553 h_step_14923 h_step_16542 h_step_48143 h_step_34162
  ⟨h_step_8009, h_step_6947 g.place g.aux_sym_7155 h_step_8844 h_step_14923 h_step_48143 h_step_48417 h_step_34162 h_step_25935
    h_step_8009⟩

end aux_sym_5167.AuxNs6225.aux_sym_3661
