import Proofs.NumberField.NumberFieldMatrixPrime3
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe15
import Proofs.General.AuxLeLemmas198
set_option autoImplicit false
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_4729.AuxNs4961

theorem aux_sym_9715 (aut : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (aux_sym_8675 : aux_sym_7188.complexDef_243) (fn : auxDef_5492) (cr : aux_sym_5162.auxDef_3520) (aux_sym_10648 : aux_sym_5162.auxDef_3111) : auxDef_2190 := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.aux_sym_2442 (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (aux_sym_255 B (aux_sym_2745 B (by omega)) (aux_sym_255 B (j := 0) le_rfl le_rfl)) (aux_sym_2745 B (by omega))) (aux_sym_151 l)),
    fun p _ v j q => aux_sym_5162.aux_sym_6650.of_det_prime_lem_2 aut cn sl aux_sym_8675 fn aux_sym_10648 h i.aux_sym_9820 n p v j (by omega)⟩

end aux_sym_4729.AuxNs5718
