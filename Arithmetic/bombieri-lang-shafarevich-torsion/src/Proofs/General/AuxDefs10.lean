import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly20

open aux_sym_4033 aux_sym_7646.B

namespace aux_sym_7646.D

structure AuxStruct216 : Prop extends AuxStruct3 where
  fld_2260 : localRingRingHomEvalDef
  fld_736 : aux_sym_4033.intermediateFieldDef_67
  aux_sym_8186 : W.AuxNs263
  fld_1367 : W.evalDef_30

structure AuxStruct94 : Prop extends AlgHomStruct where
  fld_2723 : intermediateFieldDerivationRingHomDef_7
  fld_1576 : auxDef_6631
  fld_2073 : auxDef_10629
  fld_577 : algHomDef_204
  fld_1765 : mvpolyAevalDef_40
  aux_sym_3110 : AuxNs1254
  fld_11 : ringHomSubringAevalDef
  fld_685 : auxDef_7618

structure AuxStruct312 : Prop where
  fld_85 : AuxStruct216 → numberFieldFinrankSubalgebraDef → intermediateFieldNumberFieldFinrankDef → mvpolyDef_130
  fld_1809 : AuxStruct216 → mvpolyEvalDef_36
  fld_1406 : AuxStruct216 → mvpolyAevalDef_11
  fld_2370 : AuxStruct216 → mvpolyAevalDef_11 → auxDef_6096
  summand : AuxStruct216 → submoduleIdealCardDef
  content : AuxStruct216 → submoduleIdealCardDef → auxDef_193
  proper : AuxStruct216 → auxDef_210
  fld_1837 : AuxStruct216 → auxDef_210 → submoduleRingHomDef_3
  fld_2577 : AuxStruct216 → idealRingHomDef_19
  fld_2167 : AuxStruct216 → submoduleIdealCardDef → auxDef_3958
  fld_1236 : AuxStruct216 → auxDef_193 → auxDef_210 → idealRingHomDef_19 → auxDef_2988
  fld_2510 : AuxStruct216 → submoduleIdealCardDef → submoduleRingHomDef_3 → idealRingHomDef_19 → auxDef_3958 → auxDef_2988 → idealDef_35
  aux_sym_5466 : AuxStruct216 → mvpolyEvalDef_36 → mvpolyMatrixDef_18
  fld_1413 : AuxStruct216 → mvpolyAlgHomFinsetDef_6
  fld_1897 : AuxStruct216 → (∀ a, 0 < a → AuxNs643 a 0) → auxDef_10248 → aux_sym_7646.AuxNs1184 → auxDef_12995 → ∀ a, 0 < a → mvpolyAlgHomCoeffDef a 0
  fld_2968 : AuxStruct216 → intermediateFieldAlgHomCoeffDef → auxDef_7014 → ∀ a b, 0 < a → 0 < b → mvpolyAlgHomCoeffDef a b
  fld_284 : AuxStruct216 → mvpolyDef_130 → auxDef_6096 → mvpolyMatrixDef_18 → mvpolyAlgHomFinsetDef_6 → intermediateFieldAlgHomFinsetDef
  fld_584 : AuxStruct216 → auxDef_9578
  fld_1255 : AuxStruct216 → matrixDef_31
  fld_624 : AuxStruct216 → matrixDef_31 → algHomFinsetDef_13
  fld_252 : AuxStruct216 → auxDef_9578 → algHomFinsetDef_13 → algHomFinsetDef_12
  linear : AuxStruct216 → idealDef_35 → intermediateFieldAlgHomFinsetDef → algHomFinsetDef_12 → ∀ a b, 0 < a → mvpolyAlgHomCoeffDef a b → AuxNs6701.AuxNs403 a b

structure AuxStruct313 : Prop where
  fld_1791 : AuxStruct94 → derivationSumDef_14 → ringHomDef_72
  aux_sym_2198 : AuxStruct94 → mvpolyEvalDef_36 → mvpolyMatrixSumDef_16
  fld_2729 : AuxStruct94 → submoduleIdealCardDef → submoduleRingHomDef_3 → idealFinsetDef_4
  fld_546 : AuxStruct94 → mvpolyAlgHomAevalDef_24
  fld_2454 : AuxStruct94 → ringHomAlgHomDef_46 → auxDef_7014 → mvpolyDef_130 → auxDef_6096 → mvpolyMatrixSumDef_16 → idealFinsetDef_4 → mvpolyAlgHomAevalDef_24 → intermediateFieldIdealFinsetDef
  components : AuxStruct94 → AuxNs4726
  fld_2312 : AuxStruct94 → auxDef_193 → auxDef_5131
  fld_2556 : AuxStruct94 → auxDef_193 → auxDef_210 → derivationDef_112
  fld_1071 : AuxStruct94 → derivationAlgHomComapDef
  fld_1479 : AuxStruct94 → algHomDef_94
  fld_535 : AuxStruct94 → auxDef_5131 → derivationDef_112 → derivationAlgHomComapDef → algHomDef_94 → idealRingHomAlgHomDef
  aux_sym_2811 : AuxStruct94 → intermediateFieldIdealFinsetDef → AuxNs4726 → idealRingHomAlgHomDef → AuxNs6701.AuxNs1889

theorem aux_lem_29332 (o : AuxStruct216) (q : AuxStruct312) (h_step_8820 : numberFieldFinrankSubalgebraDef) (h_step_49087 : intermediateFieldNumberFieldFinrankDef) :
    ∀ a b, 0 < a → mvpolyAlgHomCoeffDef a b → AuxNs6701.AuxNs403 a b :=
  have h_step_40823 := q.fld_85 o h_step_8820 h_step_49087
  have h_step_47317 := q.fld_1809 o
  have h_step_189 := q.fld_1406 o
  have h_step_49788 := q.fld_2370 o h_step_189
  have h_step_41800 := q.summand o
  have h_step_17978 := q.content o h_step_41800
  have h_step_1824 := q.proper o
  have h_step_48350 := q.fld_1837 o h_step_1824
  have h_step_9879 := q.fld_2577 o
  have h_step_16410 := q.fld_2167 o h_step_41800
  have h_step_29073 := q.fld_1236 o h_step_17978 h_step_1824 h_step_9879
  have h_step_2572 := q.fld_2510 o h_step_41800 h_step_48350 h_step_9879 h_step_16410 h_step_29073
  have h_step_14412 := q.aux_sym_5466 o h_step_47317
  have h_step_5204 := q.fld_1413 o
  have h_step_56090 := q.fld_284 o h_step_40823 h_step_49788 h_step_14412 h_step_5204
  have h_step_45252 := q.fld_584 o
  have h_step_43115 := q.fld_1255 o
  have h_step_38795 := q.fld_624 o h_step_43115
  have h_step_31132 := q.fld_252 o h_step_45252 h_step_38795
  have h_step_34217 := q.linear o h_step_2572 h_step_56090 h_step_31132
  h_step_34217

theorem aux_lem_10032 (o : AuxStruct216) (o' : AuxStruct94) (q : AuxStruct312) (q' : AuxStruct313) (h_step_8820 : numberFieldFinrankSubalgebraDef) (h_step_49087 : intermediateFieldNumberFieldFinrankDef)
    (h_step_10624 : ringHomAlgHomDef_46) (h_step_37879 : auxDef_7014) : AuxNs6701.AuxNs1889 :=
  have h_step_40823 := q.fld_85 o h_step_8820 h_step_49087
  have h_step_47317 := q.fld_1809 o
  have h_step_189 := q.fld_1406 o
  have h_step_49788 := q.fld_2370 o h_step_189
  have h_step_41800 := q.summand o
  have h_step_17978 := q.content o h_step_41800
  have h_step_1824 := q.proper o
  have h_step_48350 := q.fld_1837 o h_step_1824
  have h_step_39060 := q'.aux_sym_2198 o' h_step_47317
  have h_step_32485 := q'.fld_2729 o' h_step_41800 h_step_48350
  have h_step_50082 := q'.fld_546 o'
  have h_step_4361 := q'.fld_2454 o' h_step_10624 h_step_37879 h_step_40823 h_step_49788 h_step_39060 h_step_32485 h_step_50082
  have h_step_13961 := q'.components o'
  have h_step_27176 := q'.fld_2312 o' h_step_17978
  have h_step_51416 := q'.fld_2556 o' h_step_17978 h_step_1824
  have h_step_19286 := q'.fld_1071 o'
  have h_step_19132 := q'.fld_1479 o'
  have h_step_7251 := q'.fld_535 o' h_step_27176 h_step_51416 h_step_19286 h_step_19132
  have h_step_23435 := q'.aux_sym_2811 o' h_step_4361 h_step_13961 h_step_7251
  h_step_23435

end aux_sym_7646.D
