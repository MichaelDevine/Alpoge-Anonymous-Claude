import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix14

namespace aux_sym_10583
open AuxNs

def aux_sym_142 : Prop := ∀ (N d : ℕ) (f : AuxNs1847 N d), 2 ≤ d → ∀ x : Fin (N + 1) → aux_sym_7787, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787), mvpolyDef_245 W → finsetDef_150 (f.mvpolyEvalDef_15 x W)

end aux_sym_10583
