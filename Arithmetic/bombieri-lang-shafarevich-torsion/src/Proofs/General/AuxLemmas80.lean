import Proofs.General.AuxLemmas420
import Proofs.MvPolynomial.MvpolyPolyRingHomEq17
import Proofs.NumberField.NumberFieldMvpolyPoly6
import Proofs.NumberField.NumberFieldPlaceFinrankEq17
import Proofs.NumberField.NumberFieldMvpolyMatrixEq14
import Proofs.NumberField.NumberFieldPolyMatrix7
import Proofs.NumberField.NumberFieldPolyTendsto
import Proofs.NumberField.NumberFieldPolySubmoduleEqZero
import Proofs.NumberField.NumberFieldPolyMatrixNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrix32
import Proofs.General.AuxLeLemmas51
import Proofs.NumberField.NumberFieldPolyFinrankLe6
import Proofs.NumberField.NumberFieldPolyFinrankLe3
import Proofs.NumberField.NumberFieldPolyFinset2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

theorem AuxStruct23.aux_lem_30598 : AuxStruct23.AuxStruct105 where
  m0 := M.aux_lem_26207
  m1 := M.aux_lem_6705
  aux_sym_1112 := M.aux_decl_723
  aux_sym_9946 := AuxStruct23.aux_sym_9946
  aux_sym_3185 := M.aux_lem_10836
  aux_sym_8362 := M.aux_lem_29524
  aux_sym_4723 := M.aux_lem_4321
  aux_sym_7018 := M.aux_lem_2173
  aux_sym_7996 := M.aux_lem_25702
  aux_sym_9427 := M.aux_lem_14455
  aux_sym_5558 := M.aux_lem_21936
  aux_sym_8388 _ := M.aux_lem_2714
  f1 := AuxStruct23.aux_decl_182
  f2 := AuxStruct23.aux_decl_330
  aux_sym_3321 := AuxStruct23.aux_sym_3321
  aux_sym_9966 := AuxStruct23.aux_sym_9966
  aux_sym_5754 := AuxStruct23.aux_sym_5754
  aux_sym_2616 := AuxStruct23.aux_sym_2616

theorem aux_sym_10209 (de : ℕ) : AuxNs4199 de := AuxStruct23.aux_lem_9043 AuxStruct23.aux_lem_5093 AuxStruct23.aux_lem_30598 de

theorem aux_lem_20458 (de : ℕ) : numberFieldFinrankFinsetDef_26 de :=
  have aux_sym_9946 := AuxStruct23.aux_sym_9946 M.aux_lem_26207 (M.aux_decl_723 C.aux_lem_2668 M.aux_lem_26207)
  AuxStruct23.aux_lem_26952 M.aux_lem_26207 aux_sym_9946 (AuxStruct23.aux_sym_5754 aux_sym_9946 (M.aux_lem_10836 M.aux_lem_26207 aux_sym_9946)) de (aux_sym_10209 de)

end AuxNs604
