import Proofs.Galois.GaloisMvpolyMatrixDefs

namespace aux_sym_7646.K

structure AuxStruct264 : Prop where
  loc : aux_sym_141
  fld_2742 : matrixDetRingHomDef_21
  fld_2030 : aux_sym_141 → aux_decl_817
  fld_1528 : submoduleDef
  extend : aux_sym_141 → aux_decl_817 → submoduleDef → AuxNs289
  aux_sym_1717 : sumDef_159
  aux_sym_10433 : matrixDetRingHomDef_21 → sumDef_159 → matrixDetRingHomDef_16
  aux_sym_3963 : AuxNs6279
  fld_2198 : matrixDetRingHomDef_21 → AuxNs6279 → matrixDetRingHomDef_7
  fld_666 : mvpolyMatrixAevalDef_4
  invariant : matrixDetRingHomDef_21 → matrixDetRingHomDef_7 → mvpolyMatrixAevalDef_4 → AuxNs123
  fld_26 : aux_sym_141 → matrixDetRingHomDef_21 → aux_decl_817 → mvpolyMatrixDetDef_37
  tensor : matrixDetRingHomDef_21 → AuxNs289 → matrixDetRingHomDef_16 → AuxNs123 → mvpolyMatrixDetDef_37 → AuxNs213
  split : aux_sym_141 → aux_decl_817 → submoduleDef → AuxStruct11

structure AuxNs3913 : Prop where
  loc : aux_sym_141
  fld_2742 : matrixDetRingHomDef_21
  fld_2030 : aux_decl_817
  tensor : AuxNs213
  split : AuxStruct11

theorem aux_lem_1887 (q : AuxStruct264) : AuxNs3913 :=
  have h_step_23787 := q.loc
  have h_step_38451 := q.fld_2742
  have h_step_40107 := q.fld_2030 h_step_23787
  have h_step_41674 := q.fld_1528
  have h_step_27599 := q.extend h_step_23787 h_step_40107 h_step_41674
  have h_step_1370 := q.aux_sym_1717
  have h_step_53534 := q.aux_sym_10433 h_step_38451 h_step_1370
  have h_step_51343 := q.aux_sym_3963
  have h_step_5744 := q.fld_2198 h_step_38451 h_step_51343
  have h_step_38599 := q.fld_666
  have h_step_19410 := q.invariant h_step_38451 h_step_5744 h_step_38599
  have h_step_10382 := q.fld_26 h_step_23787 h_step_38451 h_step_40107
  have h_step_40916 := q.tensor h_step_38451 h_step_27599 h_step_53534 h_step_19410 h_step_10382
  have h_step_1523 := q.split h_step_23787 h_step_40107 h_step_41674
  ⟨h_step_23787, h_step_38451, h_step_40107, h_step_40916, h_step_1523⟩

end aux_sym_7646.K
