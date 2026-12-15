import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.X
open MatrixLinearNs2372
variable {g : ℕ}

def IsNcardAbsExistsPred12 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∃ 𝒬 : Set (Set (ArtinGaloisNs1088 g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, Atypical (forms Γ) Γ S V Q ∧ IsMvpolyPolyExistsPred94 K M (dim (forms Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | WittSubspaceNs904 Γ T ∧ Q ⊆ T} T ∧ IsSubmoduleAbsExistsPred56 Γ ω' T) ∧
    ∀ W, Atypical (forms Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def IsCoreArithmeticLtPred48 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) → ∀ S V, WittSubspaceNs904 Γ S → Closed2 (forms Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree D K → IsMvpolyPolyAbsExistsPred30 K M δ V →
      IsNcardAbsExistsPred12 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def IsCoreArithmeticLtPred14 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → IsCoreArithmeticLtPred48 g M (towerBound g M) (ackermannBound M)

end CoreArithmeticNs1418.X
