import Proofs.TensorLiouville.NMatrixLinearLe
import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.MatrixLinear.MatrixLinearNs1428PolynomialRingsNs1822
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372 (ConvexMeasureNs1122 ex)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4 ackermannBound IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 ComplexAnalyticNs22)

section
variable (D : PolynomialRingsNs280)
def IsAbsPropPred2 (γ : matrixLinearDef_768 D.n) : CoreArithmeticNs1920 D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def CoreArithmeticNs1730 (g : CoreArithmeticNs1920 D.n ℝ) : Prop := N.MatrixLinearNs34 D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def tensorKronecker (x : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def matrixMatrixDef_4 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := ‖D.detDef_26 (tensorKronecker D y) y‖
def AbelianHeightsNs314 (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ k ≤ C
def idealIdealDef (γ : matrixLinearDef_768 D.n) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := f (arithmeticAction γ y) / D.detDef_26 (IsAbsPropPred2 D γ) y ^ k
def MatrixLinearNs2538 (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := ∀ (a : D.MatrixLinearNs1498), ∀ x ∈ D.X, ∀ j (y : ℝ → IsPolynomialRingsEqPred490 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.SchemesCurvesNs116 (a.sumDef_266 (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.detDef_26 (D.e2 (a.sumDef_266 (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def AbelianHeightsNs112 (a : D.MatrixLinearNs1498) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → ε * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ k ≤ ‖f y‖
structure SubmoduleStruct68 (a : D.MatrixLinearNs1498) (x h : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  det_eq_lem_342 : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  IsConvexMeasureLtPred44 : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)))
end

def IsDiffAbsExistsPred : Prop := ∀ D : PolynomialRingsNs280,
  (∀ g, N.MatrixLinearNs34 D g → ∀ x ∈ D.X, ∀ y, N.IsTensorLiouvilleMemPred2 D g x y → D.detDef_26 g x ≠ 0 ∧ (∀ g', D.detDef_26 (g' * g) x = D.detDef_26 g' y * D.detDef_26 g x) ∧
    matrixMatrixDef_4 D y * ‖D.detDef_26 g x‖ ^ 2 = ‖D.detDef_26 (tensorKronecker D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, CoreArithmeticNs1730 D g → CoreArithmeticNs1730 D g⁻¹ ∧ ∀ y ∈ D.X, N.IsTensorLiouvilleMemPred2 D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → CoreArithmeticNs1730 D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → matrixMatrixDef_4 D x * matrixMatrixDef_4 D y < ‖D.detDef_26 (tensorKronecker D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < matrixMatrixDef_4 D y ∧ matrixMatrixDef_4 D y ≤ 1 ∧ ‖y‖ * matrixMatrixDef_4 D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * matrixMatrixDef_4 D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, CoreArithmeticNs1730 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def IsAnalyticNormExistsPred2 : Prop := ∀ (D : PolynomialRingsNs280) (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ), Set.MapsTo β MatrixLinearNs4 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) MatrixLinearNs4 → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ MatrixLinearNs4, ‖β u‖ ≤ C * ackermannBound u ^ c
def IsTensorLiouvilleEventuallyPred12 : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (IsPolynomialRingsEqPred490 D.n ℝ)), 0 < c → D.ArtinGaloisNs1668 U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.submoduleAbsDef U y₁ ∧ D.PolynomialRingsNs6 P c y) → ∃ (a b : D.MatrixLinearNs1498) (x₀ h : IsPolynomialRingsEqPred490 D.n ℝ), SubmoduleStruct68 b x₀ h ∧
    (∀ j, submoduleDef_248 (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j))) ∧ a.K ⊆ D.submoduleAbsDef U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.submoduleAbsDef U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y
def IsSumEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498) U x₀, D.ArtinGaloisNs1668 U x₀ → (∀ j, submoduleDef_248 (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ),
  a.m + k = D.finrankDef_12 U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.submoduleAbsDef U x₀ → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → y ∈ D.submoduleAbsDef U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.submoduleAbsDef U x₀] x₀, ∃ p ∈ O,
    N.IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def MatrixLinearNs1270 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : CoreArithmeticNs1920 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.detDef_26 g y ≠ 0) ∧ ∀ f ∈ D.IsNormAbsExistsPred8, ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k) ∧ AbelianHeightsNs314 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => f (arithmeticAction γ.1 y) / D.detDef_26 (g * IsAbsPropPred2 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.detDef_26 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁) ^ k) atTop (𝓝 0)
def IsDetEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.IsNormAbsExistsPred8) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * G y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, G (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • (IsAbsPropPred2 D γ * G y)
def IsCompactCardNormExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (ι : Type) (g : ι → CoreArithmeticNs1920 D.n ℂ) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.ComplexAnalyticNs154 (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.detDef_26 (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.detDef_26 (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.detDef_26 (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.detDef_26 (g i) y ^ k) ∈ D.IsNormAbsExistsPred8 ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.detDef_26 (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.detDef_26 (g i) y ^ k‖ ≤ ε
def IsCardNormExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280) (b : D.MatrixLinearNs1498) x₀ h, SubmoduleStruct68 b x₀ h → ∃ (g : CoreArithmeticNs1920 D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (b.sumDef_266 z) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ (φ = fun x => D.detDef_26 (g * IsAbsPropPred2 D γ) x.1) ∧ ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def IsTensorLiouvilleExistsPred30 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.ArtinGaloisNs1668 U y₁ → ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧
  (∀ y ∈ D.submoduleAbsDef U y₁, D.PolynomialRingsNs6 P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.submoduleAbsDef U y₁ ∧ (∀ j, submoduleDef_248 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs112 a k f
def IsTensorLiouvilleIffPred8 : Prop := ∀ D : PolynomialRingsNs280, (∃ 𝓜 : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.IsNormAbsExistsPred8) ∧ (∀ g, D.detDef_26 g ∈ D.IsNormAbsExistsPred8) ∧
  ∀ γ k f, IsMatrixLinearEqPred634 D.L D.y₀ γ → (f ∈ D.IsNormAbsExistsPred8 → idealIdealDef D γ k f ∈ D.IsNormAbsExistsPred8) ∧ (∀ M, D.ArtinGaloisNs1316 M k f → D.ArtinGaloisNs1316 M k (idealIdealDef D γ k f)) ∧
    (AbelianHeightsNs314 D k f → AbelianHeightsNs314 D k (idealIdealDef D γ k f))
def IsAnalyticCompactExpExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) (a : D.MatrixLinearNs1498) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y) ∧
  ∀ k f, D.ArtinGaloisNs1316 M k f → ∃ Θ : (Fin a.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.detDef_26 (D.e2 (a.sumDef_266 z)) x ^ k = f y) ∧
    (MatrixLinearNs2538 D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def IsArtinGaloisEqPred1510 : Prop := ∀ (D : PolynomialRingsNs280) k f, 0 < k → AbelianHeightsNs314 D k f → MatrixLinearNs2538 D k f

end PureShimura.CombinatoricsGraphNs1064
