import Proofs.MvPolynomial.MvpolyMatrixDet227
import Proofs.MvPolynomial.MvpolyMatrixDet212
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero11
import Proofs.General.AuxDefs62

set_option autoImplicit false
namespace AuxNs1671.AuxNs5249
theorem den (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) : auxDef_4243 := fun _ _ _ h₀ _ _ _ _ e =>
  aux_lem_1216 e a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 a.l.aux_sym_8447 a.G.f.fld_267 a.G.f.fld_1768 x.hc x.aux_sym_4794 aux_sym_1524 h₀
theorem aux_lem_16291 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) : auxDef_13417 := fun _ _ _ h₀ _ _ _ _ e _ h =>
  ⟨fun _ _ => det_complex_ne_zero_lem_3 aux_sym_1524 h₀, mvpoly_matrix_eq_lem_17 e aux_sym_1524 h₀ a.l.aux_sym_8447 x.hc x.aux_sym_4794 h⟩
theorem aux_lem_32327 (a : AuxStruct182) (aux_sym_1524 : auxDef_11238) : linearMapComplexNormDef := fun _ _ _ h₀ _ _ _ _ e => linear_map_complex_le_lem e a.l.aux_sym_1008 a.l.aux_sym_8447 a.G.f.fld_267 aux_sym_1524 h₀
end AuxNs1671.AuxNs5249
