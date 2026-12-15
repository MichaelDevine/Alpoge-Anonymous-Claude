import Proofs.CoreArithmetic.CoreArithmeticNs192AbsExistsPred10
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192
open Matrix Complex CoreArithmeticNs192.ConvexMeasureNs1588
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie MatrixLinearNs1568 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR matrix_linear_eq_zero_of_mvpoly_poly_lem_124 polynomial_rings_prop_of_mvpoly_poly_lem_412 artinGaloisDef_872 artin_galois_exists_of_submodule_lem ConvexMeasureCellNs8 ArtinGaloisNs1668 ConvexMeasureNs1540 submoduleAbsDef TensorLiouvilleNs68)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def matrixMatrixDef_34 (δ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure NormStruct (X : Set (ArtinGaloisNs1088 g)) (M b : ℕ) (u : ArtinGaloisNs1088 g → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs154 X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ b
structure AbelianHeightsNs16 (𝔥 : Lie g) {G : Type} [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : G → ArtinGaloisNs1088 g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) : Prop where
  matrix_linear_eq_lem_14106 : SchemesCurvesNs262 𝔥 a j w
  polynomial_rings_prop_lem_952 : ConvexMeasureCellNs8 g M 𝒯
  matrix_linear_prop_lem_2132 : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, CoreArithmeticNs42 𝔥 a j w γ δ
  sep : ∀ δ ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ IsAbsExistsPred6 𝔥, arithmeticAction δ.1 τ ∈ IsAbsExistsPred6 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ IsAbsExistsPred6 𝔥,
    a γ σ = arithmeticAction δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def IsPolynomialRingsExistsPred286 : Prop := ∀ g, (∀ (δ : IsMultiplicativeSpectrumPoint g) τ, convexMeasureDef_382 (matrixMatrixDef_34 δ) τ = arithmeticAction δ.1 τ ∧ coreArithmeticDef_2830 (matrixMatrixDef_34 δ) τ = den δ.1 τ) ∧
  (∀ δ : IsMultiplicativeSpectrumPoint g, matrixMatrixDef_34 δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : ArtinGaloisNs1088 g, convexMeasureDef_382 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, ComplexAnalyticNs154 (absDef_314 g) (fun τ => (coreArithmeticDef_2830 u τ).det) ∧ (∀ p q, ComplexAnalyticNs154 (absDef_314 g) fun τ => convexMeasureDef_382 u τ p q) ∧
    ∀ τ ∈ absDef_314 g, convexMeasureDef_382 u τ ∈ absDef_314 g ∧ artinGaloisDef_132 (convexMeasureDef_382 u τ) = u * artinGaloisDef_132 τ * u⁻¹ ∧
      ‖(coreArithmeticDef_2830 u τ).det‖ ^ 2 * ((convexMeasureDef_382 u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        convexMeasureDef_382 (v * u) τ = convexMeasureDef_382 v (convexMeasureDef_382 u τ) ∧ coreArithmeticDef_2830 (v * u) τ = coreArithmeticDef_2830 v (convexMeasureDef_382 u τ) * coreArithmeticDef_2830 u τ
def MatrixLinearNs1080 : Prop := ∀ g (𝔥 : Lie g) τ₀, ConvexMeasureNs1540 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M₀ δ.1 1 →
  ∀ τ ∈ IsAbsExistsPred6 𝔥, arithmeticAction δ.1 τ ∈ IsAbsExistsPred6 𝔥 → MatrixLinearNs1586 𝔥 (matrixMatrixDef_34 δ)
def MatrixLinearNs1328 : Prop := ∀ g (𝔥 : Lie g) τ₀, ConvexMeasureNs1540 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, MatrixLinearNs1586 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N δ.1 1 → MatrixLinearNs1586 𝔥 (matrixMatrixDef_34 δ) → ∃ δ' : IsMultiplicativeSpectrumPoint g, u * matrixMatrixDef_34 δ = matrixMatrixDef_34 δ' * u
def IsCoreArithmeticEqPred2256 : Prop := IsPolynomialRingsExistsPred286 → MatrixLinearNs1328 → IsCoreArithmeticExistsPred230
def CoreArithmeticNs1006 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∀ b u, NormStruct (submoduleAbsDef 𝔩 τ₀) M b u →
  Closed2 (submoduleAbsDef 𝔩 τ₀) (artinGaloisDef_872 M) {τ ∈ submoduleAbsDef 𝔩 τ₀ | u τ = 0}
def MatrixLinearNs698 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w G₀ M 𝒯, AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ forms 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ NormStruct (IsAbsExistsPred6 𝔥) M b fun τ => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * f τ ^ e
def MatrixLinearNs672 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w G₀ M 𝒯, AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = arithmeticAction δ.1 τ) ∧
    ∀ h ∈ artinGaloisDef_872 M, ∃ f ∈ forms 𝔥 a j w Λ, ∀ τ ∈ IsAbsExistsPred6 𝔥, f τ = 0 ↔ h τ = 0
def MatrixLinearNs2598 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w, SchemesCurvesNs262 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ forms 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ forms 𝔥 a j w Λ, ∀ τ ∈ IsAbsExistsPred6 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ forms 𝔥 a j w Γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def CoreArithmeticNs2082 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w G₀ M 𝒯, AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, Closed2 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Γ) W ↔ Closed2 (IsAbsExistsPred6 𝔥) (artinGaloisDef_872 M) W ∧ IsAbsExistsPred10 a Γ W = W
def IsCoreArithmeticEqPred1182 : Prop := CoreArithmeticNs1006 → MatrixLinearNs698 → MatrixLinearNs672 → MatrixLinearNs2598 → CoreArithmeticNs2082
def MatrixLinearNs1186 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w, SchemesCurvesNs262 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ h_step_hyp_25170 ≤ 𝔥, a γ '' IsAbsExistsPred6 𝔨 = IsAbsExistsPred6 h_step_hyp_25170
def CoreArithmeticNs1856 : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop), MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕 →
  MatrixLinearNs2372.F.IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 → PolynomialRingsNs272 S → D ⊆ S → (∀ Z Z', Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  MatrixLinearNs2372.F.ArtinGaloisStruct628 D 𝓕 ∧ (∀ W, Subvariety X 𝓕 W → W ⊆ S → Subvariety D 𝓕 (W ∩ D)) ∧ chains_2 D 𝓕 D = chains_2 X 𝓕 S ∧
    MatrixLinearNs2372.F.IsAbsExistsPred300 D 𝓕 (fun Y => ∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 → IsAbsEqPred30 D 𝓕 fun Y => ∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Y = T ∩ D)
def MvpolyPolyTotDegStruct32 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) j w G₀ M 𝒯, AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ forms 𝔥 a j w ⊤, ∀ τ₀ ∈ IsAbsExistsPred6 𝔥, f τ₀ ≠ 0 → ∃ k f', IsForm 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ IsAbsExistsPred6 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ IsAbsExistsPred6 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def IsMatrixLinearEqPred862 : Prop := MatrixLinearNs1080 → MatrixLinearNs672 → MatrixLinearNs2598 → CoreArithmeticNs2082 → MatrixLinearNs1186 → CoreArithmeticNs1856 → Quantitative

example {A : Type} (X : Set A) 𝓕 PolynomialRingsNs272 : IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 = MatrixLinearNs2372.F.IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 ∧
  AtypFinite X 𝓕 PolynomialRingsNs272 = MatrixLinearNs2372.F.AtypFinite X 𝓕 PolynomialRingsNs272 := ⟨rfl, rfl⟩

end CoreArithmeticNs192
