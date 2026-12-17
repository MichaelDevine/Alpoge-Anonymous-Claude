import Proofs.NumberField.NumberFieldMvpolyMatrix118
import Proofs.MvPolynomial.MvpolyMatrixSubgroupDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def mvpolySubgroupComplexDef_2 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + r) d e))
  (Γ : Subgroup (aux_sym_5458 (g + r))) (C : ℝ), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ aux_sym_10858 g r) →
  (∀ γ ∈ Γ, AuxNs3229 γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(aux_sym_9323 (sym p.2.1 : aux_sym_3628 (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, aux_sym_8744 (sym p.2.1 : aux_sym_3628 (g + r)) - aux_sym_8744 (sym q.2.1 : aux_sym_3628 (g + r)) ∈ aux_sym_2832.aux_sym_13 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, auxDef_2505 Y →
      A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)
end aux_sym_2832.aux_sym_7288
