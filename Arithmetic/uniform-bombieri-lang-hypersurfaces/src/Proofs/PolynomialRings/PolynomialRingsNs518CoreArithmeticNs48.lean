module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def CoreArithmeticNs48 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ),
    f.PolynomialRingsNs74 → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) →
      (∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightSumDef (choice f u s)

def ArtinGaloisNs1996 : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogMvpolyPolyNeZeroPred G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ), ¬ f.IsNcardAbsLePred4 B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) ∧ ∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end Arithmetic2.PolynomialRingsNs518
