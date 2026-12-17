import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

def AuxNs60 : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (T : AuxNs3324 S Ω) (c : ℕ),
  T.AuxNs6419 c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.AuxNs163 u β → ∃ (n : ℕ) (g : T.aux_sym_3475 u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.aux_sym_8606 u J e₀ θ v → v.aux_sym_10637 g (θ * n : ℕ)
