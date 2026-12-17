import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe4
import Proofs.NumberField.NumberFieldMatrixFinrank51

set_option autoImplicit false
namespace aux_sym_2832.aux_sym_2594
open aux_sym_2832.aux_sym_7288

structure aux_sym_1782 : Prop where
  h0 : auxDef_6
  h1 : AuxNs474
  n1 : aux_sym_10678
  aux_sym_6544 : AuxNs197
  nz : matrixDef_173
  p1 : aux_sym_918
  aux_sym_2364 : aux_sym_2948
  rel : auxDef_3761
  aux_sym_1323 : aux_sym_4884
  aux_sym_4257 : aux_sym_10036
  aux_sym_3362 : numberFieldFinrankComplexDef_7
  aux_sym_10871 : aux_sym_6067
  aux_sym_7739 : AuxNs4059
  pt : AuxNs189
  dg : finrankDef_59
  c1 : AuxNs335
  c2 : aux_sym_2246
  aux_sym_3486 : submoduleDef_125
  beta : aux_sym_2594.traceFinrankDef_2

theorem aux_lem_3419 (x : Ext) (h : aux_sym_1782) : auxDef_1879 :=
  aux_lem_20865 x h.h0 h.h1 h.aux_sym_3362 h.beta h.c2 (aux_sym_642 x) (aux_sym_1047 x) h.aux_sym_3486 (aux_lem_4195 x h.h0 h.h1 h.n1 h.aux_sym_10871 h.aux_sym_7739 h.pt h.dg
    (aux_sym_1168 h.h0 h.h1 h.n1 h.aux_sym_6544 h.nz h.aux_sym_2364 (aux_sym_1492 h.h1 h.p1 h.aux_sym_1323) h.aux_sym_4257 h.rel) (aux_lem_21653 x) (aux_lem_21308 x) h.c1)

theorem aux_lem_25822 (x : Ext) : finrankDef_41 := aux_lem_15201 x (aux_sym_1047 x)

end aux_sym_2832.aux_sym_2594
