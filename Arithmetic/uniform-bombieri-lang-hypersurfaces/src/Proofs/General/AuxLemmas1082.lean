module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix19
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixInjective

@[expose] public section

namespace AuxNs3019

theorem aux_lem_21631 (h_step_26427 : weierstrassComplexDef_6) (h_step_6052 : weierstrassNumberFieldZmodDef) :
    weierstrassNumberFieldMatrixDef_13 :=
  of_weierstrass_number_field_lem_5 (zmod_eq_of_weierstrass_number_field_lem h_step_26427 h_step_6052)

end AuxNs3019
