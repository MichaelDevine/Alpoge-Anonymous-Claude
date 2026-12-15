import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsSubmoduleAbsExistsPred40 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, ArtinGaloisNs1668 𝔥 τ → ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, SchemesCurvesNs30 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) N'

end MatrixLinearNs2372
