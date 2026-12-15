import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree
open Filter Topology

def IsTendstoNormEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : CoreArithmeticNs1920 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.detDef_26 g y₁‖ = matrixMatrixDef_4 D y₁ ∧ ∀ f ∈ D.IsNormAbsExistsPred8, ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k) ∧ AbelianHeightsNs314 D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.detDef_26 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁) ^ k) atTop (𝓝 0)
def IsCoreArithmeticExistsPred302 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ a ∈ 𝒞, arithmeticAction γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs112 a k f


end PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree
