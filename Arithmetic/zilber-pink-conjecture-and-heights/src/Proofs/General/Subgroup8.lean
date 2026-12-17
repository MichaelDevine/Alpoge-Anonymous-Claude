import Proofs.IntermediateField.IntermediateFieldMatrixFinrank13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671

def aux_sym_309 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ → 0 < M →
    (∀ γ, auxDef_4889 L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : AuxNs985 L J₀ Γ, ∀ S, AuxNs5216 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.AuxNs6552 ∅ d J

end aux_sym_6671
