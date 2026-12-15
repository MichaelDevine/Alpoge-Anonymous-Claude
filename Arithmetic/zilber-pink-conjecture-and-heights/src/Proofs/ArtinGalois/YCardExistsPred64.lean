import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.Y
open MatrixLinearNs2372 MvPolynomial
variable {g : ℕ} (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (ArtinGaloisNs1088 g))

def IsCardExistsPred64 : Prop := ∃ 𝒬 : Finset (Set (ArtinGaloisNs1088 g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, WittSubspaceNs904 Γ Q ∧ Q ⊆ V ∧ IsMvpolyPolyExistsPred94 K M (dim (forms Γ) Q) ω Q ∧ IsSubmoduleAbsExistsPred56 Γ ω' Q) ∧
    ∀ S, WittSubspaceNs904 Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def IsMvpolyPolyAbsExistsPred48 : Prop := Subvariety (forms Γ) V → ∀ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ PolynomialRingsNs232 K k P ∧ (∃ τ ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P ≠ 0) ∧
    ∀ T, WittSubspaceNs904 Γ T → T ⊆ S → dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S → ∀ τ ∈ V ∩ T, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P = 0

def IsCardAbsExistsPred10 : Prop := Subvariety (forms Γ) V → dim (forms Γ) V = 1 → ∀ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (ArtinGaloisNs1088 g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, WittSubspaceNs904 Γ T → T ⊆ S → dim (forms Γ) T + 2 ≤ dim (forms Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = arithmeticAction γ.1 τ₀) ∧ PolynomialRingsDegreesNs K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | WittSubspaceNs904 Γ T₀ ∧ τ ∈ T₀} T₀ ∧ IsSubmoduleAbsExistsPred56 Γ ω' T₀

def WittSubspaceWeightsNs4 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms Γ) V →
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree D K → IsMvpolyPolyAbsExistsPred30 K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      IsCardExistsPred64 Γ K M ω ω' V ∧ IsMvpolyPolyAbsExistsPred48 Γ K M ω V ∧ IsCardAbsExistsPred10 Γ K M ω ω' V

def Uniform2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ C κ, WittSubspaceWeightsNs4 g M C κ
def PolynomialRingsNs966 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → WittSubspaceWeightsNs4 g M (towerBound g M) (ackermannBound M)

def PolynomialRingsNs24 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ absDef_314 g, PolynomialRingsDegreesNs ⊥ M d τ →
    ∃ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ τ ∈ S} S ∧ IsSubmoduleAbsExistsPred56 Γ ((ackermannBound M * d : ℝ) ^ ackermannBound M) S

end CoreArithmeticNs1418.Y
