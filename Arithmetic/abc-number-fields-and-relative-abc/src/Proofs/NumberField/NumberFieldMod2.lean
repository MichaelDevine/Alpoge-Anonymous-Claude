import Proofs.General.AuxLemmas1330
import Proofs.NumberField.NumberFieldFinrankLog46

namespace aux_sym_5167.AuxNs1036
open aux_sym_4157 NumberField

def AbcRelativeFixedDegreeInternal : Prop := ∀ r n : ℕ,
  AuxNs108.AuxNs3189 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def SharpInequalityFixedDegreeInternal : Prop := ∀ d n : ℕ, SharpInequalityAtInternal d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

theorem aux_lem_32873 (h : AbcRelativeFixedDegreeInternal) : SharpInequalityFixedDegreeInternal := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this

end aux_sym_5167.AuxNs1036
