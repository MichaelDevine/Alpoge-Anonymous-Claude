import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsCoreArithmeticExistsPred248 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ →
  (∀ N, CombinatoricsGraphNs10 c τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N → MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔩) X → ∃ N : ℕ, SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def IsCoreArithmeticExistsPred64 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), CombinatoricsGraphNs10 c τ → WittSubspaceNs20 𝔩 τ →
  SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N → N ≤ X → MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) X → ∃ N', CoreArithmeticNs2664 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def IsAbsExistsPred312 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : IsMultiplicativeSpectrumPoint g) D v, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔫 τ →
  ArtinGaloisNs1668 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ submoduleAbsDef 𝔫 τ → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ') → MatrixLinearNs80 𝔷 D v →
  ∀ a b i j, |((γ.1 * matrix_linear_exists_lem_20 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def IsCardAbsExistsPred16 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 15 R₀ ∧
  ∀ (τ : ArtinGaloisNs1088 g) (X Y : ℕ), CombinatoricsGraphNs10 c τ → ∃ S : Finset (ArtinGaloisNs1088 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : IsMultiplicativeSpectrumPoint g), CoreArithmeticNs236 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X → τ' ∈ submoduleAbsDef 𝔫 τ → MatrixLinearNs946 𝔫 t τ' →
    |(t * t).trace| ≤ Y → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ') → arithmeticAction γ.1 τ' ∈ S
def IsFinrankCardExistsPred16 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) (S : Finset (ArtinGaloisNs1088 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, ConvexMeasureConeNs2 k σ → ∃ (τ' : ArtinGaloisNs1088 g) (u : _) (γ : IsMultiplicativeSpectrumPoint g), SchemesCurvesNs244 σ τ τ' u ∧ arithmeticAction γ.1 τ' ∈ S) →
  ∃ k₁, ArtinGaloisNs846 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def IsCoreArithmeticExistsPred216 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → τ₁ ∈ submoduleAbsDef 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
  CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end MatrixLinearNs2372.MatrixLinearNs1854
