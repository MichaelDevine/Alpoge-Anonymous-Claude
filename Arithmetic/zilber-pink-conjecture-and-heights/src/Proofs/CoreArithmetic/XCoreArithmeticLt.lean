import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.X
open MatrixLinearNs2372

def IsCoreArithmeticLtPred12 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed2 (forms Γ) V → ∀ δ D K, FinitelyGeneratedOfDegree D K → IsMvpolyPolyAbsExistsPred30 K M δ V → ∀ W, Optimal (forms Γ) Γ V W →
    IsMvpolyPolyAbsExistsPred30 Set.univ M (absDef_436 12 (towerBound g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end CoreArithmeticNs1418.X
