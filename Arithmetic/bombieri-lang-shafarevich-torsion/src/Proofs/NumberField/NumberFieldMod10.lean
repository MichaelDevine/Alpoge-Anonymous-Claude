import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.NumberField.NumberFieldPlaceValuationLe3
set_option autoImplicit false

namespace aux_sym_4033

theorem AuxNs3309 : AuxNs1830 := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, aux_sym_3389, aux_sym_8407, hb⟩ := AuxNs5660.aux_sym_229 (AuxNs5660.aux_lem_14144 K) S g hg
  rw [h] at aux_sym_8407
  exact ⟨γ, b, aux_sym_3389, aux_sym_8407.trans (AuxNs5660.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end aux_sym_4033
