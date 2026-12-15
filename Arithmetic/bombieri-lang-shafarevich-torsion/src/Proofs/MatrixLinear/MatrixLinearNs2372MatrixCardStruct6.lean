import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def MatrixCardStruct6 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), ConvexMeasureNs1494 c Q χ → Q.PosDef ∧ ConvexMeasureNs1494 c' Q⁻¹ fun i => (χ i)⁻¹
def MatrixCardStruct22 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), ConvexMeasureNs1494 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def IsAbsExistsPred98 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ →
  ConvexMeasureNs1494 c' (matrixMatrixDef_250 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im)) i j| ≤ 1
def SubmoduleMatrixCardStruct8 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), ConvexMeasureNs1494 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixMatrixDef_80 A)ᵀ * Q * matrixMatrixDef_80 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixMatrixDef_80 A)ᵀ * Q ∈ Submodule.span ℝ (matrixMatrixDef_80 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end MatrixLinearNs2372
