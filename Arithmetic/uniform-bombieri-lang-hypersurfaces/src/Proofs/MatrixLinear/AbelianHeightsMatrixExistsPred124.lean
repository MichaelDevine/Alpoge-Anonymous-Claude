module
public import Proofs.PolynomialRings.AbelianHeightsSumMatrix4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

def IsMatrixExistsPred124 : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, IsDiffSubmoduleMatrixEqPred (a + b) τ F → F ∈ IsSubmoduleMatrixAbsExistsPred6 a b τ

def IsMatrixLinearExistsPred200 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_102 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧ eval x (mvpolyPolyProdDef_52 T) ≠ 0) →
        x ∈ IsMvpolyPolyIdealExistsPred106 g M

def IsMatrixExistsPred114 : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧ eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T) ≠ 0

def IsMatrixExistsPred60 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0

def IsMatrixDetMemPred8 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (matrixMatrixDef_46 γ τ).det ∧ Siegel (matrixMatrixDef_50 γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          matrixMatrixDef_50 (γ' * γ) τ = matrixMatrixDef_50 γ' (matrixMatrixDef_50 γ τ)

def IsMatrixDetExistsPred42 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def IsMatrixDetExistsPred20 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((matrixMatrixDef_50 γ' τ).map Complex.im).det ≤ ((matrixMatrixDef_50 γ τ).map Complex.im).det

def IsMatrixExistsPred182 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsMatrixAbsSumLePred c (matrixMatrixDef_50 γ τ)

def IsMatrixLinearEqPred906 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixDetExistsPred42 → IsMatrixDetExistsPred20 → IsMatrixExistsPred182

def IsMatrixLtPred38 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel τ →
    ∀ u : Fin g → ℤ, IsDiffSubmoduleMatrixEqPred a τ (sumMatrixDef_4 a τ u)

def IsSubmoduleMatrixLtPred : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel τ →
    ∀ f : (Fin g → ℂ) → ℂ, IsDiffSubmoduleMatrixEqPred a τ f → f ∈ Submodule.span ℂ (Set.range (sumMatrixDef_4 a τ))

def IsMatrixSumLtPred4 : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → Siegel τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      sumMatrixDef_4 a τ u z * sumMatrixDef_4 b τ v z =
        ∑' d : Fin g → ℤ, matrixDef_368 a b τ u v d * sumMatrixDef_4 (a + b) τ (u + v + (a : ℤ) • d) z

def IsMatrixExpAbsExistsPred : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    IsMatrixAbsSumLePred c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def IsMatrixExistsPred252 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      ∀ F : (Fin g → ℂ) → ℂ, IsDiffSubmoduleMatrixEqPred (a + b) τ F → F ∈ IsSubmoduleMatrixAbsExistsPred6 a b τ

def IsMatrixLinearEqPred932 : Prop :=
  IsMatrixLtPred38 → IsSubmoduleMatrixLtPred → IsMatrixSumLtPred4 → IsMatrixExpAbsExistsPred → IsMatrixExistsPred252

def IsMatrixDetIffPred4 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          IsDiffSubmoduleMatrixEqPred a (matrixMatrixDef_50 γ τ) f ↔
            IsDiffSubmoduleMatrixEqPred a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def IsMatrixLinearEqPred494 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixExistsPred252 → IsMatrixDetIffPred4 →
    IsMatrixExistsPred124

end Arithmetic2.AbelianHeights
