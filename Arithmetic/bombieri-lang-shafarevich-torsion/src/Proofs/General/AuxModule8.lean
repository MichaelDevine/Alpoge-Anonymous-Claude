import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq19
set_option autoImplicit false

theorem aux_sym_3085.P.row (aux_sym_7488 : aux_sym_3085.auxDef_8356) (aux_sym_7111 : aux_sym_3085.mvpolyIdealCardDef_3) : aux_sym_3085.auxDef_4219 := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => aux_sym_3085.P.AuxNs2019.aux_sym_216 aux_sym_7488 aux_sym_7111 (m.ext L h) m.cut m.le.1 ν a b hb
