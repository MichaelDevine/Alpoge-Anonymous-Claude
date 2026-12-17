import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.NumberField.NumberFieldMvpolyMatrix131
set_option autoImplicit false
noncomputable section
namespace AuxNs893.L
open aux_sym_9078 aux_sym_2832
open aux_sym_3620 (E)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_7939 aux_sym_10014)
def numberFieldFinrankDef_91 : Prop := ∀ g M, AuxNs34 7 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end AuxNs893.L
