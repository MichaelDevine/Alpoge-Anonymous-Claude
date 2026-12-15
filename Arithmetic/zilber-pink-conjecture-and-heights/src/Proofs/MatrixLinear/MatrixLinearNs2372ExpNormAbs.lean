import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsExpNormAbsExistsPred2 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ absDef_314 g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ → ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ) ∧
    sumDef_590 (arithmeticAction γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |artinGaloisDef_132 (arithmeticAction γ.1 τ) i j| ≤ C * (1 + Y)
def IsNormLePred2 : Prop := ∀ g (τ : ℂ → ArtinGaloisNs1088 g), ComplexAnalyticNs154 (artinGaloisDef_934 τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ absDef_314 g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • matrixMatrixDef_250 (τ 0) - matrixMatrixDef_250 (τ t)).PosSemidef ∧ ((3 : ℝ) • matrixMatrixDef_250 (τ t) - matrixMatrixDef_250 (τ 0)).PosSemidef
def CardStruct106 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, ArtinGaloisNs1668 𝔥 τ → ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, SchemesCurvesNs30 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) N'

end MatrixLinearNs2372
