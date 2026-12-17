import Proofs.Finset.ExpFinsetCardEq2
import Proofs.Convex.ConvexMvpolyMatrix3
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_4314 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ aux_sym_3620.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ AuxNs465 g c c' η

end aux_sym_9078
