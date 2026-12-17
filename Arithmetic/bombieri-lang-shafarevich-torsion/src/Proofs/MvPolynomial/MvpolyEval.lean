import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyMatrixDetMem

set_option autoImplicit false
namespace aux_sym_7646

theorem aux_lem_7619 : AuxNs1114 → idealEvalDef := fun h N c k _ G κ x h0 d =>
  aux_sym_3867.aux_decl_50 G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end aux_sym_7646
