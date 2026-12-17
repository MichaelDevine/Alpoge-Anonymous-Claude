import Proofs.General.AuxLemmas463
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq

namespace AuxNs4304

open aux_sym_5167.aux_sym_6953.AuxNs6654

theorem aux_lem_4493 : mvpolyMatrixComplexDef_53 auxDef_7617 := fun g => ⟨by
  unfold auxDef_7617
  positivity, fun _ h _ _ => complex_eq_of_mvpoly_eval_lem_2 h two_ne_zero even_two⟩

end AuxNs4304
