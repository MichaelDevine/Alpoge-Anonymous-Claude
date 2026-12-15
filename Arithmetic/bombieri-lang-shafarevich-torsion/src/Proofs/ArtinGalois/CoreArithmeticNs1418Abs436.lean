import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def absDef_436 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ absDef_436 k x

def PolynomialRingsNs232 {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def IsMvpolyPolyAbsExistsPred30 (K : Set ℂ) (M δ : ℕ) (V : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (MatrixLinearNs1568 g M) ℂ), (∀ P ∈ 𝒢, PolynomialRingsNs232 K δ P) ∧
    V = {τ ∈ absDef_314 g | ∀ P ∈ 𝒢, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P = 0}

def IsMvpolyPolyExistsPred94 (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∀ c : Fin (w + 2) → MatrixLinearNs1568 g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ PolynomialRingsNs232 K e P ∧
    ∀ τ ∈ W, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ c) P = 0

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def IsSubmoduleAbsExistsPred56 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (ω : ℝ) (S : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∃ (γ : IsMultiplicativeSpectrumPoint g) (𝔥 : Lie g), S = abelian_heights_le_lem_94 Γ (arithmeticAction γ.1 '' IsAbsExistsPred6 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AbelianHeightsNs14 g ℤ, B = combinatoricsGraphDef_32 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def FewOptimal (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (ArtinGaloisNs1088 g)) : Prop :=
  {W | Optimal (forms Γ) Γ V W}.Finite ∧ ({W | Optimal (forms Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal (forms Γ) Γ V W → IsMvpolyPolyExistsPred94 K M (dim (forms Γ) W) ω W ∧
      ∃ S, IsLeast {S | WittSubspaceNs904 Γ S ∧ W ⊆ S} S ∧ IsSubmoduleAbsExistsPred56 Γ ω' S

def ConvexMeasureNs48 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms Γ) V →
    (∃ δ D K, FinitelyGeneratedOfDegree D K ∧ IsMvpolyPolyAbsExistsPred30 K M δ V) ∧
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree D K → IsMvpolyPolyAbsExistsPred30 K M δ V →
      FewOptimal Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def Uniform2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ C κ, ConvexMeasureNs48 g M C κ

def core_arithmetic_eq_of_matrix_lem_476 (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def ackermannBound (M : ℕ) : ℕ := ack 5 (M + 999)
def towerBound (g M δ e : ℕ) : ℕ := absDef_436 (16 * g ^ 4 + 40) (δ + e + ackermannBound M)

def PolynomialRingsNs966 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ConvexMeasureNs48 g M (towerBound g M) (ackermannBound M)

theorem PolynomialRingsNs966.ncard_eq_lem (h : PolynomialRingsNs966) : Uniform2 := fun g =>
  ⟨core_arithmetic_eq_of_matrix_lem_476 g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end CoreArithmeticNs1418
