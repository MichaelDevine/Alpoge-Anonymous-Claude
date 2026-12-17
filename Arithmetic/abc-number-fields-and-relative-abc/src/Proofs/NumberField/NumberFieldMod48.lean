import Proofs.General.AuxLemmas1330
import Proofs.NumberField.NumberFieldFinrankLog46

namespace aux_sym_5167.AuxNs108
open NumberField

theorem sharpInequalityAllDegrees_of_relative (h : auxDef_1802) : aux_sym_4157.SharpInequalityAllDegreesInternal :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, aux_sym_4157.aux_sym_8097] using this

end aux_sym_5167.AuxNs108
