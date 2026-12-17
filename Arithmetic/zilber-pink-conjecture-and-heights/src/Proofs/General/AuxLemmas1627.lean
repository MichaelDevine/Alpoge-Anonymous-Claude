import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.Polynomial.PolyComplexAnalyticLe

set_option autoImplicit false
namespace aux_sym_4729.AuxNs475.AuxNs1202

theorem aux_sym_676 : auxDef_1136 := fun a _ _ _ P p hA hD => (aux_decl_388 a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end aux_sym_4729.AuxNs475.AuxNs1202
