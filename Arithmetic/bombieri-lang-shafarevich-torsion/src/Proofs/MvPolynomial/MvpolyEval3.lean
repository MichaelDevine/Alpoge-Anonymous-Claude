import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyMatrixDetMem

set_option autoImplicit false
namespace aux_sym_7646

theorem aux_lem_30251 : AuxNs1114 := fun _ _ _ _ G κ x h0 d =>
  ⟨aux_sym_3867.aux_sym_3864 G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), aux_sym_3867.aux_sym_9145 x⟩

end aux_sym_7646
