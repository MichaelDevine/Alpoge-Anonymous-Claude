import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex

def IsLogExistsPred26 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def SubmoduleMatrixCardStruct16 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), CoreArithmeticNs1748 E J θ → CombinatoricsGraphNs12 k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  CoreArithmeticNs92 E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (ConvexMeasureNs1108 J (artinGaloisDef_98 ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + matrixNormSumDef E J (artinGaloisDef_98 ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * artinGaloisDef_26 E w w' = z

end MatrixLinearNs790
