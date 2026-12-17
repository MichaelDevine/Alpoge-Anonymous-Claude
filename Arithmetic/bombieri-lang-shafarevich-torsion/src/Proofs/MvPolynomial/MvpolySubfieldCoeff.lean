import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.IntermediateField.IntermediateFieldValuationDerivation18
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe6
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058
open MvPolynomial Module aux_sym_10583 aux_sym_10004
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def subfieldCoeffEvalDef (E : Subfield L) (z : auxDef_270 L N) : Prop :=
  ∀ (G : AuxNs223 L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def prodDef_13 (Φ : Fin (N + 1) → AuxNs223 L N) (a b : ℕ) (g : AuxNs223 L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end AuxNs6818.aux_sym_6058
