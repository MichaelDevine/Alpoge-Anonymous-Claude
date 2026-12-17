import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs4
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly30

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs
noncomputable section

theorem aux_lem_24567 {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end aux_sym_10583
