module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsMvpolyPolyLogHeightExistsPred14 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + ε * logHeightSumDef x + log |(discr F : ℝ)| + C

def IsAbelianHeightsEqPred714 : Prop := AbcStatement.IsAbelianHeightsExistsPred258 → IsMvpolyPolyLogHeightExistsPred14

end Arithmetic2.PolynomialRingsNs518
