import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.ComplexAnalyticNs108DiffOnDiff
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsDiffExistsPred : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ y : PlacedSiteTensor g ℝ, ∃ F : complexAnalyticDef_90 g → PlacedSiteTensor g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ ArtinGaloisNs2080 g, (complexAnalyticDef_62 (IsAbsExistsPred380 w) (IsAbsExistsPred380 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → AbelianHeightsNs314 B (IsAbsExistsPred380 w) →
    (AbelianHeightsNs314 μ y → AbelianHeightsNs314 (B ^ c * μ) (F w)) ∧ (AbelianHeightsNs314 μ (F w) → AbelianHeightsNs314 (B ^ c * μ) ((complexAnalyticDef_62 (IsAbsExistsPred380 w) (IsAbsExistsPred380 w) ^ 2) y))
def IsExpCardExistsPred6 : Prop := ∀ g c₀, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y Z : ℝ),
  ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → Y ≤ Z → ∃ (v : PlacedSiteTensor g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ AbelianHeightsNs314 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, IsComplexAnalyticMemPred8 𝔥 (τ false) ∧ MatrixLinearNs80 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def IsPolynomialRingsExistsPred228 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B η : ℝ) (v : PlacedSiteTensor g ℤ),
  ConvexMeasureNs1988 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → PolynomialRingsNs1658 (ρ false) A B → AbelianHeightsNs314 B v → ∀ τ ∈ 𝒯, AbelianHeightsNs314 B (artinGaloisDef_132 (τ false)) →
  complexAnalyticDef_62 (artinGaloisDef_132 (τ false)) (artinGaloisDef_132 (τ false)) (submoduleDef_244 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, ConvexMeasureNs104 A c γ →
    AbelianHeightsNs314 η ((complexAnalyticDef_62 (artinGaloisDef_132 (arithmeticAction (ρ false γ).1 (τ false))) (artinGaloisDef_132 (arithmeticAction (ρ false γ).1 (τ false))) ^ 2) (submoduleDef_244 v))) →
  ∀ τ' ∈ 𝒯, complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false)) (submoduleDef_244 v) = 0
def IsExpExistsPred12 : Prop := ∀ g c₀, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ),
  ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), IsComplexAnalyticMemPred8 𝔥 (τ false) ∧
    SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, ArtinGaloisNs1668 𝔥 (τ' false)
def IsExpExistsPred4 : Prop := ∀ g c₀, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ) (α κ : IsMultiplicativeSpectrumPoint g) b 𝔥 N v
  (K : ℕ), ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ absDef_314 g → (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (arithmeticAction κ.1 b) → s true ≠ arithmeticAction κ.1 (s false) →
  ConvexMeasurePermNs (s false) (Y ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 →
    ∀ v' : PlacedSiteTensor g ℤ, ArtinGaloisClosureNs K c fun γ =>
      CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹))
def IsExpExistsPred14 : Prop := ∀ g c₀, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ) (α : IsMultiplicativeSpectrumPoint g) (T : G) 𝔥 N v
  (K : ℕ), ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (arithmeticAction (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PolynomialRingsNs660 ((ρ false T).1 - 1) →
  ConvexMeasurePermNs (s false) (Y ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 →
    ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1))

end MatrixLinearNs2372.ComplexAnalyticNs108
