import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.C

open MvPolynomial
open AuxNs4326 (aux_sym_7125)

noncomputable section

def auxDef_6276 : Prop :=
  ∀ (n : ℕ) (aux_sym_5270 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic aux_sym_5270 z → z ∈ aux_sym_5270) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ))).IsPrime ∧
    aux_sym_2662.mvpolyIdealComplexDef_34 (Ideal.map (MvPolynomial.map (algebraMap aux_sym_5270 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ))) = aux_sym_7125 aux_sym_5270 ξ

end

end AuxNs3786.C
