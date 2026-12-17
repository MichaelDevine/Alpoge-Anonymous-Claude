import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs34 aux_sym_10647)
open AuxNs2521 (aux_sym_6097)

def finsetCardDef_72 : Prop := ∀ n₀ : ℕ, primeDef_117 fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → aux_sym_3628 e)
  (a : ι → aux_sym_5046 D.n (aux_sym_1633 p)), AuxNs34 p M → (M * N * p) ^ c < s.card → θ ∈ aux_sym_2902 D p → (∀ i ∈ s, aux_sym_1963 (P i) γ ∧ aux_sym_22 (P i) ((P i).aux_decl_212 θ) ∧
    a i ∈ aux_sym_2902 D p ∧ (∀ k, AuxNs3969 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ AuxNs3969 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ aux_sym_8795 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.aux_sym_6952 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ aux_sym_22 ((P i).aux_decl_212 η) (P j)
def primeFinsetDef_5 : Prop := ∀ D : AuxStruct54, ∃ (N₀ : ℕ) (𝒮 : Finset (aux_sym_5046 D.n ℚ)), (∀ P ∈ 𝒮, aux_sym_10647 N₀ P) ∧ ∀ (p N : ℕ) (a : aux_sym_5046 D.n (aux_sym_1633 p)), p.Prime →
  Lie.AuxNs120 D.L a → AuxNs3969 N a → ∃ P ∈ 𝒮, ∃ d α, AuxNs6498.aux_sym_10430 D D d α ∧ AuxNs3969 1 (a⁻¹ * aux_sym_4055 p (α * P))
def AuxNs1939 : Prop := ∀ (D : AuxStruct54) 𝔱 x s, AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end aux_sym_6671.aux_sym_4504
