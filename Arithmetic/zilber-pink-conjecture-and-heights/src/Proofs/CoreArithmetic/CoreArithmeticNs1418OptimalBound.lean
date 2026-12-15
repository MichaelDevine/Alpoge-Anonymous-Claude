import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436

set_option autoImplicit false
namespace CoreArithmeticNs1418
open MatrixLinearNs2372

def OptimalBound (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms Γ) V → ∀ δ, IsMvpolyPolyAbsExistsPred30 Set.univ M δ V →
    {W | Optimal (forms Γ) Γ V W}.Finite ∧ {W | Optimal (forms Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, Optimal (forms Γ) Γ V W → IsMvpolyPolyExistsPred94 Set.univ M (dim (forms Γ) W) (C δ) W

def EffectiveBound : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → OptimalBound g M fun δ => ack 8 (δ + M)

end CoreArithmeticNs1418
