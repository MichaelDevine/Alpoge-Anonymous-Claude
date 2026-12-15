module
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix738

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def IsMatrixNormExistsPred2 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (CoreArithmeticNs3768 g M))
      (e' : Equiv.Perm (CoreArithmeticNs3768 g 2)), CombinatoricsGraphNs200 c τ' ∧ 0 < μ ∧
      (∀ a s, IsCombinatoricsGraphEqPred28 a s → IsCombinatoricsGraphEqPred28 (e a) (e' s)) ∧
      (∀ a, ‖matrixDef_668 M τ a‖ = μ * ‖matrixDef_668 M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖matrixDetMatrixDef_8 M τ f‖ = μ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ' (e ∘ f)‖

def IsMvpolyPolyMatrixExistsPred50 (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℚ),
    P.IsHomogeneous (abelianHeightsDef_282 g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ‖MvPolynomial.aeval (matrixDef_668 M τ) P‖ ≤ C * ‖matrixDetMatrixDef_8 M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        MvPolynomial.aeval (matrixDef_668 M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (matrixDetMatrixDef_8 M τ) (Q (m - j)) * MvPolynomial.aeval (matrixDef_668 M τ) P ^ j = 0

def IsPolynomialRingsExistsPred196 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → IsMvpolyPolyMatrixExistsPred50 g M

end Arithmetic2.AbelianHeights
