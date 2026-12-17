import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly156

set_option autoImplicit false
noncomputable section
namespace AuxNs893
open aux_sym_9078 aux_sym_2832 MvPolynomial

def mvpolySubgroupComplexDef_5 : Prop := ∀ g r M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 (g + r)), (∀ γ ∈ Γ, AuxNs3229 γ) →
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_sym_10858 g r) (aux_decl_776 Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (aux_sym_3063 g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ aux_sym_10858 g r | ∀ P ∈ 𝒢, eval (aux_sym_6817 M T) P = 0} →
      {W | auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W}.Finite ∧
      {W | auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W →
        AuxNs6552 M (dim (aux_sym_10858 g r) (aux_decl_776 Γ) W) (ack 8 (δ + M + r)) W
def mvpolySubgroupComplexDef_17 : Prop := ∀ g n M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 g),
  (∀ γ : aux_sym_5458 g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, aux_sym_223 (aux_decl g n) (subgroupComplexFinsetDef Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (aux_sym_3063 g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ aux_decl g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixComplexLogDef p t)) P = 0) →
      {W | auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W}.Finite ∧
      {W | auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W →
        mvpolyComplexEvalDef_8 M (dim (aux_decl g n) (subgroupComplexFinsetDef Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end AuxNs893
