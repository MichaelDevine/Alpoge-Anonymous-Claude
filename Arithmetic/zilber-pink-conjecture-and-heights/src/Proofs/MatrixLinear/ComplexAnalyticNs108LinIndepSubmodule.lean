import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearExists
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def LinIndepSubmoduleCardStruct : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, matrix_linear_prop_of_prime_lem_26 z ∈ Submodule.span ℚ (matrix_linear_prop_of_prime_lem_26 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def IsPrimeExistsPred82 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → PlacedSiteTensor g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsMatrixLinearExistsPred384 y → 2 ≤ B → (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 (B ^ (k + 1)) (y γ)) →
  ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ φ : PlacedSiteTensor g ℤ →+ PlacedSiteTensor g ℤ,
    (∀ γ, CoreArithmeticNs1746 l (φ (y γ))) ∨ ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (φ (y γ))
def IsMatrixLinearExistsPred168 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G) (y : PlacedSiteTensor g ℤ) (B : ℝ), 2 ≤ B →
  AbelianHeightsNs314 B y → (∀ a ∈ A, AbelianHeightsNs314 B (σ a).1 ∧ AbelianHeightsNs314 B (σ a)⁻¹.1 ∧ AbelianHeightsNs314 B (σ' a).1 ∧ AbelianHeightsNs314 B (σ' a)⁻¹.1) →
  (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) ∧ AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ)) ∧
    AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, ConvexMeasureNs104 A c (w i)) ∧
    LinearIndependent ℝ (fun i => submoduleDef_244 (complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      submoduleDef_244 (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) ∈ submoduleDef_294 (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹)
def IsMatrixLinearExistsPred44 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ absDef_314 g, ∃ H : PlacedSiteTensor g ℝ, H.PosDef ∧
  (∀ y z, matrixLinearDef_164 y (matrixLinearDef_320 (artinGaloisDef_132 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (B ^ 2) H ∧ AbelianHeightsNs314 (B ^ 2) H⁻¹) ∧
  ∀ A B : AbelianHeightsNs14 g ℝ, (fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ * J (Fin g) ℝ).trace
def IsMatrixLinearExistsPred508 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, ArtinGaloisNs1668 𝔩 τ → MatrixLinearNs80 𝔩 N v → complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ) (submoduleDef_244 v) = 0 ∧
  (∀ y, matrixLinearDef_164 (y * submoduleDef_244 v - submoduleDef_244 v * y) (matrixLinearDef_320 (artinGaloisDef_132 τ) (y * submoduleDef_244 v - submoduleDef_244 v * y)) ≤ 4 * N ^ 2 * matrixLinearDef_164 y (matrixLinearDef_320 (artinGaloisDef_132 τ) y)) ∧
  (∀ B, 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * N * B ^ 4) v) ∧ (∀ x, complexAnalyticDef_62 x x (submoduleDef_244 v) = 0 → x ∈ matrixLinearDef_666 𝔩.normalizer) ∧
  ∀ (α : IsMultiplicativeSpectrumPoint g) h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536 → MatrixLinearNs80 h_step_hyp_27536 N (complexAnalyticDef_70 α * v * complexAnalyticDef_70 α⁻¹)
def IsLinIndepExistsPred8 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → PlacedSiteTensor g ℤ) (B : ℝ), ArtinGaloisNs1668 𝔩 τ → MatrixLinearNs80 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, AbelianHeightsNs314 B (x i)) → LinearIndependent ℝ (fun i => submoduleDef_244 (x i)) →
  Stab (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) (Set.range x) → (∀ y ∈ submoduleDef_294 (Set.range x), y * submoduleDef_244 v = submoduleDef_244 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, CoreArithmeticNs1746 l (x i * v - v * x i)) → l ∣ m
def IsMatrixLinearExistsPred70 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, ConvexMeasureNs1988 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, PolynomialRingsNs1658 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, ArtinGaloisNs1668 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : PlacedSiteTensor g ℤ), (∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def IsMatrixLinearExistsPred582 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  ConvexMeasureNs1988 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → PolynomialRingsNs1658 (ρ false) A B → AbelianHeightsNs314 B (complexAnalyticDef_68 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PolynomialRingsNs660 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, ArtinGaloisNs1668 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def IsCoeffLePred14 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 𝔥 h_step_hyp_41076 (N : ℕ), ConvexMeasureNs1988 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → IsComplexAnalyticMemPred8 h_step_hyp_41076 (τ false) → SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N →
  ArtinGaloisNs1668 h_step_hyp_41076 (s false) → ConvexMeasurePermNs (s false) ((N + 2) ^ c)

end MatrixLinearNs2372.ComplexAnalyticNs108
