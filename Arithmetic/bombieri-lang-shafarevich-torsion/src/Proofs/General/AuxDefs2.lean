import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly51
import Proofs.General.AuxDefs22

namespace aux_sym_7646.K

structure AuxStruct310 : Prop extends AuxNs3913 where
  aux_sym_7306 : aux_sym_4033.intermediateFieldDerivationAlgHomDef_6
  aux_sym_940 : aux_sym_4033.AuxNs99
  fld_2861 : aux_sym_4033.finsetDef_181
  fld_997 : aux_sym_4033.derivationAlgHomSumDef
  fld_776 : aux_sym_4033.algHomComapDef_2
  aux_sym_871 : aux_sym_7646.auxDef_8291
  fld_1748 : aux_sym_7646.auxDef_13400
  fld_2946 : aux_sym_7646.derivationDef_26
  aux_sym_5811 : aux_sym_7646.aux_sym_8435
  rings : aux_sym_7646.AuxNs934
  fld_2293 : aux_sym_7646.AuxNs2660
  fld_2755 : B.derivationSubalgebraDef_5
  aux_sym_7649 : aux_sym_9017.auxDef_12162
  aux_sym_9242 : aux_sym_9017.auxDef_14280
  aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef
  aux_sym_9394 : aux_sym_9017.cardDef_144
  rel : aux_sym_9017.auxDef_3761
  aux_sym_4751 : aux_sym_9017.auxDef_5391
  pow : aux_sym_9017.auxDef_12860
  eta : aux_sym_9017.auxDef_8522
  aux_sym_4978 : aux_sym_9017.auxDef_7272
  aux_sym_1508 : aux_sym_9017.auxDef_13631
  aux_sym_4855 : aux_sym_9017.algHomComapDef_14
  aux_sym_5807 : aux_sym_9017.AuxNs4880
  aux_sym_7975 : aux_sym_9017.submoduleDef_7
  aux_sym_7694 : aux_sym_9017.prodDef_39
  aux_sym_4358 : aux_sym_9017.sumProdDef_18
  aux_sym_2548 : aux_sym_3197.algHomFinsetDef_6

structure AuxStruct287 : Prop where
  fields : AuxStruct310 → AuxNs4657
  aux_sym_3786 : AuxStruct310 → algHomComapDef_11
  atlas : AuxStruct310 → AuxNs4657 → AuxStruct20
  aux_sym_5388 : AuxStruct310 → auxDef_14225
  fld_1577 : AuxStruct310 → algHomExpDef_2
  germ : AuxStruct310 → Germ
  aux_sym_8128 : AuxStruct310 → AuxStruct20 → auxDef_14225 → algHomExpDef_2 → Germ → auxDef_10151
  positive : AuxStruct310 → aux_sym_368
  fld_2332 : AuxStruct310 → derivationMatrixDef
  aux_sym_5969 : AuxStruct310 → AuxNs1114
  aux_sym_8654 : AuxStruct310 → auxDef_10079
  count : AuxStruct310 → auxDef_10079 → AuxNs20
  constants : AuxStruct310 → AuxNs340
  restrict : AuxStruct310 → AuxNs206
  fld_187 : AuxStruct310 → auxDef_2076
  fld_1876 : AuxStruct310 → auxDef_8777
  fld_1453 : AuxStruct310 → algHomSumProdDef
  aux_sym_3489 : AuxStruct310 → derivationRingHomAlgHomDef_20
  diagonal : AuxStruct310 → auxDef_8777 → algHomSumProdDef → derivationRingHomAlgHomDef_20 → AuxNs385
  contra : AuxStruct310 → intermediateFieldDerivationDef_14
  aux_sym_3167 : AuxStruct310 → auxDef_10151 → aux_sym_368 → derivationMatrixDef → AuxNs1114 → AuxNs20 → AuxNs340 → AuxNs206 → auxDef_2076 → AuxNs385 → intermediateFieldDerivationDef_14 → auxDef_4246
  fld_2361 : AuxStruct310 → AuxNs4657 → algHomComapDef_11 → algHomComapDef_13
  aux_sym_4046 : AuxStruct310 → AuxNs4657 → algHomComapDef_11 → AuxNs1271
  aux_sym_2905 : AuxStruct310 → AuxNs4657 → auxDef_1343
  fld_1032 : AuxStruct310 → auxDef_2076 → auxDef_4246 → algHomComapDef_13 → AuxNs1271 → auxDef_1343 → derivationMatrixDetDef_20
  toFrame : AuxStruct310 → derivationMatrixDetDef_20 → auxDef_6560

theorem aux_lem_28438 (o : AuxStruct310) (q : AuxStruct287) : auxDef_4246 ∧ auxDef_6560 :=
  have h_step_6739 := q.fields o
  have h_step_46766 := q.aux_sym_3786 o
  have h_step_42853 := q.atlas o h_step_6739
  have h_step_4251 := q.aux_sym_5388 o
  have h_step_1386 := q.fld_1577 o
  have h_step_37764 := q.germ o
  have h_step_27541 := q.aux_sym_8128 o h_step_42853 h_step_4251 h_step_1386 h_step_37764
  have h_step_14745 := q.positive o
  have h_step_47834 := q.fld_2332 o
  have h_step_39555 := q.aux_sym_5969 o
  have h_step_46273 := q.aux_sym_8654 o
  have h_step_22293 := q.count o h_step_46273
  have h_step_27334 := q.constants o
  have h_step_9141 := q.restrict o
  have h_step_47128 := q.fld_187 o
  have h_step_4720 := q.fld_1876 o
  have h_step_26217 := q.fld_1453 o
  have h_step_47229 := q.diagonal o h_step_4720 h_step_26217 (q.aux_sym_3489 o)
  have h_step_16405 := q.contra o
  have h_step_30300 := q.aux_sym_3167 o h_step_27541 h_step_14745 h_step_47834 h_step_39555 h_step_22293 h_step_27334 h_step_9141 h_step_47128 h_step_47229 h_step_16405
  have h_step_34504 := q.fld_2361 o h_step_6739 h_step_46766
  have h_step_18060 := q.aux_sym_4046 o h_step_6739 h_step_46766
  have h_step_11854 := q.aux_sym_2905 o h_step_6739
  have h_step_1444 := q.fld_1032 o h_step_47128 h_step_30300 h_step_34504 h_step_18060 h_step_11854
  have h_step_6373 := q.toFrame o h_step_1444
  ⟨h_step_30300, h_step_6373⟩

end aux_sym_7646.K
